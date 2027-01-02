#![forbid(unsafe_code)]
use cranelift_codegen::{ir::{types, InstBuilder}, settings::{self, Configurable}};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataDescription, FuncId, Module, Linkage};
use cranelift_object::{ObjectBuilder, ObjectModule};
use sha2::{Digest, Sha256};

use atto_assembly_validator::structured::{self, Op64, Program, Rmw, Shape, Step, Tails, Type as Width, Words, ACTOR_SLOTS, TAIL_BIT, WORDS};
fn plan(bytes: &[u8]) -> Result<Vec<Step>, &'static str> {
    if bytes.get(4) == Some(&3) { return structured::plan(bytes); }
    atto_assembly_validator::validate(bytes)?;
    use atto_assembly::Op::*;
    let mut steps = Vec::new();
    for op in atto_assembly::decode(bytes)? {
        steps.push(match op {
            Const(n) => Step::Const(n),
            Return => break,
            Add => Step::Binary(2),
            Sub => Step::Binary(3),
            Mul => Step::Binary(4),
            And => Step::Binary(5),
            Or => Step::Binary(6),
            Xor => Step::Binary(7),
            DivS => Step::Binary(8),
            DivU => Step::Binary(9),
            RemS => Step::Binary(10),
            RemU => Step::Binary(11),
            Shl => Step::Binary(12),
            ShrS => Step::Binary(13),
            ShrU => Step::Binary(14),
            Rotl => Step::Binary(15),
            Rotr => Step::Binary(16),
            Eq => Step::Binary(17),
            Ne => Step::Binary(18),
            LtS => Step::Binary(19),
            LtU => Step::Binary(20),
            LeS => Step::Binary(21),
            LeU => Step::Binary(22),
            GtS => Step::Binary(23),
            GtU => Step::Binary(24),
            GeS => Step::Binary(25),
            GeU => Step::Binary(26),
        });
    }
    Ok(steps)
}

use cranelift_codegen::ir::{condcodes::IntCC as CC, Block, AbiParam, AtomicRmwOp, FuncRef, InstructionData, MemFlagsData, Opcode, StackSlot, StackSlotData, StackSlotKind, SigRef, Type, Value, ValueDef};

/// How a trap leaves the program: a positive status, or its negation for the tenant VM. From v7 on it goes to
/// a block that has the host end the turn and restart the actor.
#[derive(Clone, Copy)]
enum Abi { Entry, Tenant, Restart(Block) }

/// The constant `n` in a register. On x86-64 Cranelift may put a plain constant behind the code of a function and read it
/// from there. The check of a guest library refuses that, because code may hold only instructions. An inverted constant
/// always goes to a register. Needed for constants of more than 32 bits, and for operations that take no constant.
fn constant(b: &mut FunctionBuilder<'_>, ty: Type, n: i64) -> Value {
    let inverse = if ty == types::I32 { i64::from(!(n as u32)) } else { !n };
    let inverse = b.ins().iconst(ty,inverse);
    b.ins().bnot(inverse)
}

/// The same value, but in a register if it is a constant.
fn in_register(b: &mut FunctionBuilder<'_>, value: Value) -> Value {
    let known = match b.func.dfg.value_def(value) {
        ValueDef::Result(at,_) => match b.func.dfg.insts[at] {
            InstructionData::UnaryImm { opcode: Opcode::Iconst, imm } => Some(imm.bits()),
            _ => None,
        },
        _ => None,
    };
    let ty = b.func.dfg.value_type(value);
    known.map_or(value,|n| constant(b,ty,n))
}

fn guard(b: &mut FunctionBuilder<'_>, bad: Value, status: i64, abi: Abi) {
    let fail = if let Abi::Restart(fail) = abi { fail } else { b.create_block() };
    let ok = b.create_block();
    b.ins().brif(bad, fail, &[], ok, &[]);
    let (ty, code) = match abi {
        Abi::Entry => (types::I32, status),
        Abi::Tenant => (types::I64, -status),
        Abi::Restart(_) => return b.switch_to_block(ok),
    };
    b.switch_to_block(fail);
    let code = b.ins().iconst(ty, code);
    b.ins().return_(&[code]);
    b.switch_to_block(ok);
}

fn binary(b: &mut FunctionBuilder<'_>, n: u8, x: Value, y: Value, abi: Abi) -> Result<Value,String> {
    let y = if (8..=11).contains(&n) { in_register(b,y) } else { y };
    if (8..=11).contains(&n) {
        let zero = b.ins().icmp_imm_s(CC::Equal,y,0);
        guard(b,zero,1,abi);
        if n == 8 {
            let min = b.ins().icmp_imm_s(CC::Equal,x,i32::MIN as i64);
            let neg = b.ins().icmp_imm_s(CC::Equal,y,-1);
            let overflow = b.ins().band(min,neg);
            guard(b,overflow,2,abi);
        }
    }
    let y = if (12..=16).contains(&n) { b.ins().band_imm_s(y,31) } else { y };
    Ok(match n {
        2 => b.ins().iadd(x,y),
        3 => b.ins().isub(x,y),
        4 => b.ins().imul(x,y),
        5 => b.ins().band(x,y),
        6 => b.ins().bor(x,y),
        7 => b.ins().bxor(x,y),
        8 => b.ins().sdiv(x,y),
        9 => b.ins().udiv(x,y),
        10 => {
            let x = in_register(b,x);
            let a = b.ins().sextend(types::I64,x);
            let d = b.ins().sextend(types::I64,y);
            let r = b.ins().srem(a,d);
            b.ins().ireduce(types::I32,r)
        }
        11 => b.ins().urem(x,y),
        12 => b.ins().ishl(x,y),
        13 => b.ins().sshr(x,y),
        14 => b.ins().ushr(x,y),
        15 => b.ins().rotl(x,y),
        16 => b.ins().rotr(x,y),
        17..=26 => {
            let cc = [CC::Equal, CC::NotEqual, CC::SignedLessThan, CC::UnsignedLessThan,
                CC::SignedLessThanOrEqual, CC::UnsignedLessThanOrEqual, CC::SignedGreaterThan,
                CC::UnsignedGreaterThan, CC::SignedGreaterThanOrEqual, CC::UnsignedGreaterThanOrEqual];
            let pred = b.ins().icmp(cc[n as usize-17],x,y);
            b.ins().uextend(types::I32,pred)
        }
        _ => return Err("opcode".into()),
    })
}

/// Traps instead of wrapping. The statuses are 1 zero divisor, 2 no room in an i64 and 8 shift count.
fn binary64(b: &mut FunctionBuilder<'_>, op: Op64, x: Value, y: Value, abi: Abi) -> Value {
    let compare = |b: &mut FunctionBuilder<'_>, cc| { let pred = b.ins().icmp(cc,x,y); b.ins().uextend(types::I32,pred) };
    match op {
        Op64::Add | Op64::Sub | Op64::Mul => {
            let (result, overflow) = match op {
                Op64::Add => b.ins().sadd_overflow(x,y),
                Op64::Sub => b.ins().ssub_overflow(x,y),
                _ => {
                    let (x, y) = (in_register(b,x), in_register(b,y));
                    b.ins().smul_overflow(x,y)
                }
            };
            guard(b,overflow,2,abi);
            result
        }
        Op64::Div | Op64::Rem => {
            let y = in_register(b,y);
            let zero = b.ins().icmp_imm_s(CC::Equal,y,0);
            guard(b,zero,1,abi);
            let minus = b.ins().icmp_imm_s(CC::Equal,y,-1);
            if op == Op64::Div {
                let min = constant(b,types::I64,i64::MIN);
                let min = b.ins().icmp(CC::Equal,x,min);
                let overflow = b.ins().band(min,minus);
                guard(b,overflow,2,abi);
                return b.ins().sdiv(x,y);
            }
            // The remainder by -1 is that by 1, and has no case that the machine cannot do.
            let one = constant(b,types::I64,1);
            let y = b.ins().select(minus,one,y);
            b.ins().srem(x,y)
        }
        Op64::And => b.ins().band(x,y),
        Op64::Or => b.ins().bor(x,y),
        Op64::Xor => b.ins().bxor(x,y),
        Op64::Shl | Op64::ShrS | Op64::ShrU => {
            let bad = b.ins().icmp_imm_s(CC::UnsignedGreaterThan,y,63);
            guard(b,bad,8,abi);
            match op {
                Op64::Shl => b.ins().ishl(x,y),
                Op64::ShrS => b.ins().sshr(x,y),
                _ => b.ins().ushr(x,y),
            }
        }
        Op64::Eq => compare(b,CC::Equal),
        Op64::Ne => compare(b,CC::NotEqual),
        Op64::Lt => compare(b,CC::SignedLessThan),
        Op64::Le => compare(b,CC::SignedLessThanOrEqual),
        Op64::Gt => compare(b,CC::SignedGreaterThan),
        Op64::Ge => compare(b,CC::SignedGreaterThanOrEqual),
    }
}

pub fn compile(bytes: &[u8]) -> Result<Vec<u8>, String> {
    compile_with_limit(bytes, 256)
}

/// Trusted deployment policy may restrict the accessible prefix of v3 memory.
/// The physical stack allocation is 260 bytes: 256 guest bytes plus padding that a masked
/// four-byte access may touch during misspeculation. Charge the full allocation.
/// Cache artifacts by both module identity and limit.
pub fn compile_with_limit(bytes: &[u8], limit: u32) -> Result<Vec<u8>, String> {
    if !(4..=256).contains(&limit) { return Err("invalid memory limit".into()); }
    if matches!(bytes.get(4), Some(4..=9)) { return Err("v4 to v9 run only in a tenant VM".into()); }
    let steps = plan(bytes)?;
    let checked = bytes[4] >= 2;
    if cfg!(target_endian="big") && bytes[4] == 3 { return Err("little endian required".into()); }
    let mut module = object(false)?;
    let mut ctx = module.make_context();
    ctx.func.signature.returns.push(AbiParam::new(types::I32));

    let config = module.target_config();
    let ptr = config.pointer_type();
    if checked { ctx.func.signature.params.push(AbiParam::new(ptr)); }
    let symbol = if checked { "atto_entry_checked" } else { "atto_entry" };
    let id = module.declare_function(symbol, Linkage::Export, &ctx.func.signature).map_err(|e| e.to_string())?;
    let mut fbctx = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let frame = if bytes[4] == 3 {
            let mem = b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot,260,2));
            let zero = b.ins().iconst(types::I32,0);
            for i in 0..65 { b.ins().stack_store(ptr,zero,mem,i*4); }
            Some(Frame { memory: Memory::Stack(mem), size: limit, mask: 255, slots: slots(&mut b,256), input: None, words: None, host: None, turn: None })
        } else { None };
        let result = one(body(&mut b, ptr, &steps, frame, Abi::Entry)?)?;
        if checked {
            let out = b.block_params(entry)[0];
            b.ins().store(MemFlagsData::new(),result,out,0);
            let zero = b.ins().iconst(types::I32,0);
            b.ins().return_(&[zero]);
        } else { b.ins().return_(&[result]); }
        b.seal_all_blocks();
        b.finalize(config);
    }
    module.define_function(id, &mut ctx).map_err(|e| e.to_string())?;
    module.finish().emit().map_err(|e| e.to_string())
}

fn object(pic: bool) -> Result<ObjectModule, String> {
    let mut flags = settings::builder();
    if pic { flags.set("is_pic", "true").map_err(|e| e.to_string())?; }
    let isa = cranelift_native::builder().map_err(|e| e.to_string())?
        .finish(settings::Flags::new(flags)).map_err(|e| e.to_string())?;
    Ok(ObjectModule::new(ObjectBuilder::new(isa, "atto", cranelift_module::default_libcall_names()).map_err(|e| e.to_string())?))
}

/// Where guest memory lives. The guest supplies only the offset, never the base.
#[derive(Clone, Copy)]
enum Memory { Stack(StackSlot), Base(Value) }
#[derive(Clone, Copy)]
struct Frame {
    memory: Memory,
    /// Bytes that the program may use.
    size: u32,
    /// Memory size minus one. Eight bytes past the memory must also belong to the region, or four without v7.
    mask: i64,
    slots: StackSlot,
    /// This turn's message, from v5 on.
    input: Option<Value>,
    /// The words of this turn's message or of the start arguments, from v8 on, and whether the start step runs for the first
    /// time. No guest access can reach any of them.
    words: Option<(Value, Option<Value>)>,
    host: Option<Host>,
    /// From v9 on the memory belongs to this turn.
    turn: Option<TurnMemory>,
}

/// What a v9 turn needs for its memory and for tails. Guest code can reach nothing of it but the memory itself.
#[derive(Clone, Copy)]
struct TurnMemory {
    /// The memory, and its size minus one.
    base: Value, mask: i64,
    /// Numbers that change while the turn runs, at the offsets below.
    state: StackSlot,
    /// Bytes of the tail of this turn's message, or of the start arguments.
    tail: Value,
    /// Most bytes of a reply, and how many of them are words.
    capacity: Value, reply: i64,
    /// Where the instance has the kept words, and then the word about the kept tail.
    kept: i32, about: i32,
    /// The two places of the kept tail, and the most bytes that each has.
    places: Value, most: i64,
    bulk: Bulk,
}
/// How much of the memory is in use.
const USED: i32 = 0;
/// Offset and length of the tail of the reply.
const REPLY: i32 = 8;
/// The word about the kept tail as the last commit left it.
const COMMITTED: i32 = 24;

/// Functions of the module that work on ranges. They mask every single access, so that a mispredicted end of a loop cannot leave
/// the range either.
#[derive(Clone, Copy)]
struct Bulk { copy: FuncRef, compare: FuncRef, clear: FuncRef }

/// A range that may be copied: its base, the offset in it, and its size minus one, a power of two minus one. Eight bytes more
/// than that have to belong to it.
#[derive(Clone, Copy)]
struct Range { base: Value, at: Value, mask: i64 }

impl Bulk {
    /// Makes `length` bytes at `to` the same as those at `from` are now.
    fn copy(self, b: &mut FunctionBuilder<'_>, to: Range, from: Range, length: Value) {
        let (to_mask, from_mask) = (constant(b,types::I64,to.mask), constant(b,types::I64,from.mask));
        b.ins().call(self.copy,&[to.base,to.at,to_mask,from.base,from.at,from_mask,length]);
    }

    fn define(module: &mut ObjectModule, fbctx: &mut FunctionBuilderContext) -> Result<[FuncId; 3], String> {
        Ok([
            Self::function(module,fbctx,"atto_copy",7,|b,p| Self::copy_body(b,p))?,
            Self::function(module,fbctx,"atto_compare",5,|b,p| Self::compare_body(b,p))?,
            Self::function(module,fbctx,"atto_clear",4,|b,p| Self::clear_body(b,p))?,
        ])
    }

    /// All take and give i64. Those without a result give 0.
    fn function(module: &mut ObjectModule, fbctx: &mut FunctionBuilderContext, name: &str, params: usize, body: impl FnOnce(&mut FunctionBuilder<'_>, &[Value])) -> Result<FuncId, String> {
        let mut ctx = module.make_context();
        ctx.func.signature.params.extend((0..params).map(|_| AbiParam::new(types::I64)));
        ctx.func.signature.returns.push(AbiParam::new(types::I64));
        let id = module.declare_function(name, Linkage::Local, &ctx.func.signature).map_err(|e| e.to_string())?;
        let mut b = FunctionBuilder::new(&mut ctx.func, fbctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let params = b.block_params(entry).to_vec();
        body(&mut b,&params);
        b.seal_all_blocks();
        b.finalize(module.target_config());
        define(module, &mut ctx, id)?;
        Ok(id)
    }

    fn at(b: &mut FunctionBuilder<'_>, base: Value, from: Value, n: Value, mask: Value) -> Value {
        let offset = b.ins().iadd(from,n);
        let offset = b.ins().band(offset,mask);
        b.ins().iadd(base,offset)
    }

    /// Runs `each` for n from `n` up, as long as `n + step` is at most `length`, and gives the first n that it did not run for.
    fn up(b: &mut FunctionBuilder<'_>, n: Value, length: Value, step: i64, each: impl FnOnce(&mut FunctionBuilder<'_>, Value)) -> Value {
        let (head, round, done) = (b.create_block(), b.create_block(), b.create_block());
        let at = b.append_block_param(head,types::I64);
        b.ins().jump(head,&[n.into()]);
        b.switch_to_block(head);
        let end = b.ins().iadd_imm_s(at,step);
        let fits = b.ins().icmp(CC::UnsignedLessThanOrEqual,end,length);
        b.ins().brif(fits,round,&[],done,&[]);
        b.switch_to_block(round);
        each(b,at);
        b.ins().jump(head,&[end.into()]);
        b.switch_to_block(done);
        at
    }

    fn copy_body(b: &mut FunctionBuilder<'_>, p: &[Value]) {
        let &[to_base, to, to_mask, from_base, from, from_mask, length] = p else { unreachable!() };
        let copy = |b: &mut FunctionBuilder<'_>, n: Value, ty: Type| {
            let source = Self::at(b,from_base,from,n,from_mask);
            let value = b.ins().load(ty,MemFlagsData::new(),source,0);
            let target = Self::at(b,to_base,to,n,to_mask);
            b.ins().store(MemFlagsData::new(),value,target,0);
        };
        // A range that moves up is copied from its end, so that nothing is written before it is read.
        let same = b.ins().icmp(CC::Equal,to_base,from_base);
        let above = b.ins().icmp(CC::UnsignedGreaterThan,to,from);
        let down = b.ins().band(same,above);
        let (upward, downward, done) = (b.create_block(), b.create_block(), b.create_block());
        let zero = b.ins().iconst(types::I64,0);
        b.ins().brif(down,downward,&[],upward,&[]);
        b.switch_to_block(upward);
        let n = Self::up(b,zero,length,8,|b,n| copy(b,n,types::I64));
        Self::up(b,n,length,1,|b,n| copy(b,n,types::I8));
        b.ins().jump(done,&[]);
        b.switch_to_block(downward);
        let mut left = length;
        for (step, ty) in [(8, types::I64), (1, types::I8)] {
            let (head, round, next) = (b.create_block(), b.create_block(), b.create_block());
            let n = b.append_block_param(head,types::I64);
            b.ins().jump(head,&[left.into()]);
            b.switch_to_block(head);
            let enough = b.ins().icmp_imm_s(CC::UnsignedGreaterThanOrEqual,n,step);
            b.ins().brif(enough,round,&[],next,&[]);
            b.switch_to_block(round);
            let n_less = b.ins().iadd_imm_s(n,-step);
            copy(b,n_less,ty);
            b.ins().jump(head,&[n_less.into()]);
            b.switch_to_block(next);
            left = n;
        }
        b.ins().jump(done,&[]);
        b.switch_to_block(done);
        b.ins().return_(&[zero]);
    }

    fn compare_body(b: &mut FunctionBuilder<'_>, p: &[Value]) {
        let &[base, left, right, mask, length] = p else { unreachable!() };
        let differ = b.create_block();
        let (x, y) = (b.append_block_param(differ,types::I64), b.append_block_param(differ,types::I64));
        let zero = b.ins().iconst(types::I64,0);
        let each = |b: &mut FunctionBuilder<'_>, n: Value, ty: Type| {
            let (x, y) = (Self::at(b,base,left,n,mask), Self::at(b,base,right,n,mask));
            let (mut x, mut y) = (b.ins().load(ty,MemFlagsData::new(),x,0), b.ins().load(ty,MemFlagsData::new(),y,0));
            // The first byte counts most.
            if ty == types::I64 { (x, y) = (b.ins().bswap(x), b.ins().bswap(y)); }
            else { (x, y) = (b.ins().uextend(types::I64,x), b.ins().uextend(types::I64,y)); }
            let same = b.ins().icmp(CC::Equal,x,y);
            let next = b.create_block();
            b.ins().brif(same,next,&[],differ,&[x.into(),y.into()]);
            b.switch_to_block(next);
        };
        let n = Self::up(b,zero,length,8,|b,n| each(b,n,types::I64));
        Self::up(b,n,length,1,|b,n| each(b,n,types::I8));
        b.ins().return_(&[zero]);
        b.switch_to_block(differ);
        let less = b.ins().icmp(CC::UnsignedLessThan,x,y);
        let (minus, one) = (constant(b,types::I64,-1), constant(b,types::I64,1));
        let result = b.ins().select(less,minus,one);
        b.ins().return_(&[result]);
    }

    /// The length is a multiple of 8.
    fn clear_body(b: &mut FunctionBuilder<'_>, p: &[Value]) {
        let &[base, from, mask, length] = p else { unreachable!() };
        let zero = b.ins().iconst(types::I64,0);
        Self::up(b,zero,length,8,|b,n| {
            let at = Self::at(b,base,from,n,mask);
            b.ins().store(MemFlagsData::new(),zero,at,0);
        });
        b.ins().return_(&[zero]);
    }
}

impl TurnMemory {
    fn get(&self, b: &mut FunctionBuilder<'_>, at: i32) -> Value { b.ins().stack_load(types::I64,types::I64,self.state,at) }
    fn set(&self, b: &mut FunctionBuilder<'_>, at: i32, value: Value) { b.ins().stack_store(types::I64,value,self.state,at); }
    fn range(&self, at: Value) -> Range { Range { base: self.base, at, mask: self.mask } }

    /// Whether the range is not all in use. An offset or a length below zero is a very large one here, and no sum can wrap.
    fn outside(&self, b: &mut FunctionBuilder<'_>, at: Value, length: Value) -> Value {
        let used = self.get(b,USED);
        let end = b.ins().iadd(at,length);
        let bad = [at, length, end].map(|n| b.ins().icmp(CC::UnsignedGreaterThan,n,used));
        let some = b.ins().bor(bad[0],bad[1]);
        b.ins().bor(some,bad[2])
    }

    /// Takes zeroed memory and gives its offset.
    fn take(&self, b: &mut FunctionBuilder<'_>, size: Value, abi: Abi) -> Value {
        let bad = b.ins().icmp_imm_s(CC::UnsignedGreaterThan,size,self.mask + 1);
        guard(b,bad,9,abi);
        let size = whole_words(b,size);
        let old = self.get(b,USED);
        let used = b.ins().iadd(old,size);
        let bad = b.ins().icmp_imm_s(CC::UnsignedGreaterThan,used,self.mask + 1);
        guard(b,bad,9,abi);
        let mask = constant(b,types::I64,self.mask);
        b.ins().call(self.bulk.clear,&[self.base,old,mask,size]);
        self.set(b,USED,used);
        old
    }

    /// Starts a turn, or its start step, with a tail at offset 0.
    fn begin(&self, b: &mut FunctionBuilder<'_>, host: Host, from: Range) {
        let zero = b.ins().iconst(types::I64,0);
        let used = whole_words(b,self.tail);
        self.set(b,USED,used);
        self.set(b,REPLY,zero);
        self.set(b,REPLY + 8,zero);
        if self.most > 0 {
            let about = b.ins().load(types::I64,MemFlagsData::trusted(),host.instance,self.about);
            self.set(b,COMMITTED,about);
        }
        // The bytes after the tail, up to a whole word. Without a tail this is a word that is not in use.
        let last = b.ins().iadd_imm_s(used,-8);
        let last = b.ins().band_imm_s(last,self.mask);
        let last = b.ins().iadd(self.base,last);
        b.ins().store(MemFlagsData::new(),zero,last,0);
        self.bulk.copy(b,self.range(zero),from,self.tail);
    }

    /// One of the two places of the kept tail, 0 or 1.
    fn place(&self, b: &mut FunctionBuilder<'_>, which: Value) -> Range {
        let offset = b.ins().imul_imm_s(which,self.most + 8);
        let base = b.ins().iadd(self.places,offset);
        let zero = b.ins().iconst(types::I64,0);
        Range { base, at: zero, mask: self.most - 1 }
    }
}

/// Rounds up to a multiple of 8.
fn whole_words(b: &mut FunctionBuilder<'_>, n: Value) -> Value {
    let n = b.ins().iadd_imm_s(n,7);
    b.ins().band_imm_s(n,-8)
}

/// What a tenant turn needs for host calls. None of it is reachable by guest loads and stores.
#[derive(Clone, Copy)]
struct Host { api: Value, instance: Value, myself: Value, output: Value, output_ptr: Value, spawn: SigRef, send: SigRef, stop: SigRef, commit: SigRef, trap: SigRef }

impl Host {
    fn new(b: &mut FunctionBuilder<'_>, module: &ObjectModule, api: Value, instance: Value, myself: Value, output: Value, output_ptr: Value) -> Host {
        let mut sig = |params: &[Type], result: &[Type]| {
            let mut s = module.make_signature();
            s.params.extend(params.iter().map(|t| AbiParam::new(*t)));
            s.returns.extend(result.iter().map(|t| AbiParam::new(*t)));
            b.import_signature(s)
        };
        Host {
            api, instance, myself, output, output_ptr,
            spawn: sig(&[types::I32],&[types::I64]),
            send: sig(&[types::I64,types::I32,types::I32],&[types::I32]),
            stop: sig(&[types::I64],&[types::I32]),
            commit: sig(&[types::I32,types::I32],&[]), trap: sig(&[],&[]),
        }
    }
}

/// Byte offsets of the calls in `OresVmHostApi`.
const SEND: i32 = 24;
const SPAWN: i32 = 32;
const STOP: i32 = 40;
const TRAP: i32 = 48;
const COMMIT: i32 = 56;

/// Address of an actor slot. A slot number past the table traps, and the mask keeps a
/// mispredicted check inside the table.
fn actor_slot(b: &mut FunctionBuilder<'_>, host: Host, slot: Value, abi: Abi) -> Value {
    let bad = b.ins().icmp_imm_s(CC::UnsignedGreaterThanOrEqual,slot,i64::from(ACTOR_SLOTS));
    guard(b,bad,7,abi);
    let slot = b.ins().band_imm_s(slot,i64::from(ACTOR_SLOTS - 1));
    let slot = b.ins().uextend(types::I64,slot);
    let offset = b.ins().ishl_imm_s(slot,3);
    b.ins().iadd(host.instance,offset)
}

fn host_call(b: &mut FunctionBuilder<'_>, host: Host, sig: SigRef, field: i32, args: &[Value]) -> Option<Value> {
    let f = b.ins().load(types::I64,MemFlagsData::trusted(),host.api,field);
    let call = b.ins().call_indirect(sig,f,args);
    b.inst_results(call).first().copied()
}

/// Call the host about the actor in a slot. An empty slot gives 0 without calling.
fn with_actor(b: &mut FunctionBuilder<'_>, at: Value, call: impl FnOnce(&mut FunctionBuilder<'_>, Value) -> Option<Value>) -> Result<Value, String> {
    let target = b.ins().atomic_load(types::I64,MemFlagsData::trusted(),at);
    let (some, done) = (b.create_block(), b.create_block());
    let result = b.append_block_param(done,types::I32);
    let zero = b.ins().iconst(types::I32,0);
    b.ins().brif(target,some,&[],done,&[zero.into()]);
    b.switch_to_block(some);
    let accepted = call(b,target).ok_or("host call")?;
    let accepted = b.ins().icmp_imm_s(CC::NotEqual,accepted,0);
    let accepted = b.ins().uextend(types::I32,accepted);
    b.ins().jump(done,&[accepted.into()]);
    b.switch_to_block(done);
    Ok(result)
}

/// Bytes of a local. An i32 uses the first four.
const SLOT: i32 = 8;

/// Room for `count` locals. The programs of a validator have at most 256 up to v7, and 1,024 after that.
fn slots(b: &mut FunctionBuilder<'_>, count: u32) -> StackSlot {
    b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot,count*SLOT as u32,3))
}

/// Host address of a guest access of `bytes` bytes. Only the offset comes from the guest.
fn address(b: &mut FunctionBuilder<'_>, ptr: Type, frame: Option<Frame>, offset: Option<Value>, bytes: u32, atomic: bool, abi: Abi) -> Result<Value, String> {
    let (frame, offset) = (frame.ok_or("memory")?, offset.ok_or("addr")?);
    if let Some(turn) = frame.turn {
        let bytes = b.ins().iconst(types::I64,i64::from(bytes));
        let bad = turn.outside(b,offset,bytes);
        guard(b,bad,3,abi);
        let offset = b.ins().band_imm_s(offset,turn.mask);
        return Ok(b.ins().iadd(turn.base,offset));
    }
    let bad = b.ins().icmp_imm_s(CC::UnsignedGreaterThan,offset,i64::from(frame.size - bytes));
    guard(b,bad,3,abi);
    if atomic {
        let misaligned = b.ins().band_imm_s(offset,3);
        guard(b,misaligned,6,abi);
    }
    // The branches alone can be mispredicted. Masking keeps even a speculative access inside the
    // memory and its padding, and an atomic one aligned.
    let mask = if atomic { frame.mask & !3 } else { frame.mask };
    let offset = b.ins().band_imm_s(offset,mask);
    let base = match frame.memory {
        Memory::Stack(slot) => b.ins().stack_addr(ptr,slot,0),
        Memory::Base(base) => base,
    };
    let offset = if ptr == types::I32 { offset } else { b.ins().uextend(ptr,offset) };
    Ok(b.ins().iadd(base,offset))
}

/// The only result of a program up to v7.
fn one(results: Vec<Value>) -> Result<Value, String> {
    let [result] = results.as_slice() else { return Err("result".into()); };
    Ok(*result)
}

/// A tail to send: an offset and a length in the memory of the turn.
type Sent = Option<(TurnMemory, Value, Value)>;

/// Write a message where a turn puts what it sends, and give its length. The words are ready before anything is written.
fn message(b: &mut FunctionBuilder<'_>, host: Host, shape: Shape, start: bool, words: &[Value], tail: Sent) -> Value {
    let header = constant(b,types::I64,(shape.header(start) | if tail.is_some() { TAIL_BIT } else { 0 }) as i64);
    b.ins().store(MemFlagsData::new(),header,host.output_ptr,0);
    for (n, word) in words.iter().enumerate() { b.ins().store(MemFlagsData::new(),*word,host.output_ptr,8 + 8 * n as i32); }
    let Some((turn, at, length)) = tail else { return b.ins().iconst(types::I32,i64::from(shape.bytes())) };
    // There is room for a tail as large as the memory.
    let base = b.ins().iadd_imm_s(host.output_ptr,i64::from(shape.bytes()));
    let zero = b.ins().iconst(types::I64,0);
    turn.bulk.copy(b,Range { base, at: zero, mask: turn.mask },turn.range(at),length);
    let length = b.ins().iadd_imm_s(length,i64::from(shape.bytes()));
    b.ins().ireduce(types::I32,length)
}

/// Takes the length and the offset of a tail from the stack.
fn tail(b: &mut FunctionBuilder<'_>, turn: TurnMemory, stack: &mut Vec<Value>, abi: Abi) -> Result<(Value, Value), String> {
    let length = stack.pop().ok_or("length")?;
    let at = stack.pop().ok_or("offset")?;
    let bad = turn.outside(b,at,length);
    guard(b,bad,3,abi);
    Ok((at, length))
}

/// Takes the words of a message from the stack. A reference is read from the slot that the program names, and is 0 if that is empty.
fn operands(b: &mut FunctionBuilder<'_>, host: Host, shape: Shape, stack: &mut Vec<Value>, abi: Abi) -> Result<Vec<Value>, String> {
    let first = stack.len().checked_sub(shape.words.into()).ok_or("words")?;
    let taken = stack.split_off(first);
    Ok(taken.into_iter().zip(0..).map(|(value, n)| {
        if !shape.is_actor(n) { return value; }
        let at = actor_slot(b,host,value,abi);
        b.ins().atomic_load(types::I64,MemFlagsData::trusted(),at)
    }).collect())
}

fn body(b: &mut FunctionBuilder<'_>, ptr: Type, steps: &[Step], frame: Option<Frame>, abi: Abi) -> Result<Vec<Value>, String> {
    use Step::*;
    let mut blocks = Vec::new();
    let mut loops = Vec::new();
    let mut stack = Vec::new();
    for &op in steps {
        match op {
            Const(n) => stack.push(b.ins().iconst(types::I32,n as i64)),
            Binary(n) => {
                let y = stack.pop().ok_or("rhs")?;
                let x = stack.pop().ok_or("lhs")?;
                stack.push(binary(b,n,x,y,abi)?);
            }
            Get(n) => stack.push(b.ins().stack_load(ptr,types::I32,frame.ok_or("frame")?.slots,n as i32*SLOT)),
            Set(n) => {
                let v = stack.pop().ok_or("set")?;
                b.ins().stack_store(ptr,v,frame.ok_or("frame")?.slots,n as i32*SLOT);
            }
            If => {
                let cond = stack.pop().ok_or("condition")?;
                let yes = b.create_block();
                let no = b.create_block();
                let join = b.create_block();
                blocks.push((no,join));
                b.ins().brif(cond,yes,&[],no,&[]);
                b.switch_to_block(yes);
            }
            Else => {
                let &(no,join) = blocks.last().ok_or("else")?;
                b.ins().jump(join,&[]);
                b.switch_to_block(no);
            }
            End => {
                let (_,join) = blocks.pop().ok_or("end")?;
                b.ins().jump(join,&[]);
                b.switch_to_block(join);
            }
            Loop => {
                let (header, exit) = (b.create_block(), b.create_block());
                loops.push((header,exit));
                b.ins().jump(header,&[]);
                b.switch_to_block(header);
            }
            BreakIf => {
                let cond = stack.pop().ok_or("condition")?;
                let &(_,exit) = loops.last().ok_or("loop")?;
                let next = b.create_block();
                b.ins().brif(cond,exit,&[],next,&[]);
                b.switch_to_block(next);
            }
            EndLoop => {
                let (header,exit) = loops.pop().ok_or("loop")?;
                b.ins().jump(header,&[]);
                b.switch_to_block(exit);
            }
            Spawn(kind) => {
                let host = frame.and_then(|f| f.host).ok_or("host")?;
                let slot = stack.pop().ok_or("slot")?;
                let at = actor_slot(b,host,slot,abi);
                let kind = b.ins().iconst(types::I32,i64::from(kind));
                let actor = host_call(b,host,host.spawn,SPAWN,&[kind]).ok_or("spawn")?;
                // A refused spawn leaves the slot as it was. Another turn may use the same slot at
                // this moment, so nothing is written back and the write is atomic.
                let (filled, next) = (b.create_block(), b.create_block());
                b.ins().brif(actor,filled,&[],next,&[]);
                b.switch_to_block(filled);
                b.ins().atomic_store(MemFlagsData::trusted(),actor,at);
                b.ins().jump(next,&[]);
                b.switch_to_block(next);
                let spawned = b.ins().icmp_imm_s(CC::NotEqual,actor,0);
                stack.push(b.ins().uextend(types::I32,spawned));
            }
            Send | Send64 => {
                let host = frame.and_then(|f| f.host).ok_or("host")?;
                let value = stack.pop().ok_or("message")?;
                let slot = stack.pop().ok_or("slot")?;
                let at = actor_slot(b,host,slot,abi);
                stack.push(with_actor(b,at,|b,target| {
                    // The turn writes its reply here only when it ends, so the space is free now.
                    b.ins().store(MemFlagsData::new(),value,host.output_ptr,0);
                    let length = b.ins().iconst(types::I32,if matches!(op,Send) { 4 } else { 8 });
                    host_call(b,host,host.send,SEND,&[target,host.output,length])
                })?);
            }
            SendWords(shape) | SendTail(shape) => {
                let host = frame.and_then(|f| f.host).ok_or("host")?;
                let sent = match op {
                    SendTail(_) => { let turn = frame.and_then(|f| f.turn).ok_or("turn")?; let (at, length) = tail(b,turn,&mut stack,abi)?; Some((turn, at, length)) }
                    _ => None,
                };
                let words = operands(b,host,shape,&mut stack,abi)?;
                let slot = stack.pop().ok_or("slot")?;
                let at = actor_slot(b,host,slot,abi);
                stack.push(with_actor(b,at,|b,target| {
                    let length = message(b,host,shape,false,&words,sent);
                    host_call(b,host,host.send,SEND,&[target,host.output,length])
                })?);
            }
            SpawnWords(kind, shape) | SpawnTail(kind, _, shape) => {
                let host = frame.and_then(|f| f.host).ok_or("host")?;
                let sent = match op {
                    SpawnTail(_, most, _) => { let turn = frame.and_then(|f| f.turn).ok_or("turn")?; let (at, length) = tail(b,turn,&mut stack,abi)?; Some((turn, at, length, most)) }
                    _ => None,
                };
                let words = operands(b,host,shape,&mut stack,abi)?;
                let slot = stack.pop().ok_or("slot")?;
                let at = actor_slot(b,host,slot,abi);
                let (ask, next) = (b.create_block(), b.create_block());
                let result = b.append_block_param(next,types::I32);
                let (yes, no) = (b.ins().iconst(types::I32,1), b.ins().iconst(types::I32,0));
                if let Some((_, _, length, most)) = sent {
                    let long = b.ins().icmp_imm_s(CC::UnsignedGreaterThan,length,1 << most);
                    b.ins().brif(long,next,&[no.into()],ask,&[]);
                } else { b.ins().jump(ask,&[]); }
                b.switch_to_block(ask);
                let kind = b.ins().iconst(types::I32,i64::from(kind));
                let actor = host_call(b,host,host.spawn,SPAWN,&[kind]).ok_or("spawn")?;
                // The actor is in its slot only once it has its arguments. One that cannot get them never runs.
                let (made, filled, refused) = (b.create_block(), b.create_block(), b.create_block());
                b.ins().brif(actor,made,&[],next,&[no.into()]);
                b.switch_to_block(made);
                let length = message(b,host,shape,true,&words,sent.map(|(turn, at, length, _)| (turn, at, length)));
                let accepted = host_call(b,host,host.send,SEND,&[actor,host.output,length]).ok_or("send")?;
                b.ins().brif(accepted,filled,&[],refused,&[]);
                b.switch_to_block(filled);
                b.ins().atomic_store(MemFlagsData::trusted(),actor,at);
                b.ins().jump(next,&[yes.into()]);
                b.switch_to_block(refused);
                host_call(b,host,host.stop,STOP,&[actor]);
                b.ins().jump(next,&[no.into()]);
                b.switch_to_block(next);
                stack.push(result);
            }
            Word(n) => {
                let (words, _) = frame.and_then(|f| f.words).ok_or("words")?;
                stack.push(b.ins().load(types::I64,MemFlagsData::new(),words,8 * i32::from(n)));
            }
            Receive(n) => {
                let host = frame.and_then(|f| f.host).ok_or("host")?;
                let (words, _) = frame.and_then(|f| f.words).ok_or("words")?;
                let slot = stack.pop().ok_or("slot")?;
                let at = actor_slot(b,host,slot,abi);
                let actor = b.ins().load(types::I64,MemFlagsData::new(),words,8 * i32::from(n));
                b.ins().atomic_store(MemFlagsData::trusted(),actor,at);
            }
            First => stack.push(frame.and_then(|f| f.words).and_then(|(_, first)| first).ok_or("first run")?),
            Stop => {
                let host = frame.and_then(|f| f.host).ok_or("host")?;
                let slot = stack.pop().ok_or("slot")?;
                let at = actor_slot(b,host,slot,abi);
                stack.push(with_actor(b,at,|b,target| host_call(b,host,host.stop,STOP,&[target]))?);
            }
            Myself => {
                let host = frame.and_then(|f| f.host).ok_or("host")?;
                let slot = stack.pop().ok_or("slot")?;
                let at = actor_slot(b,host,slot,abi);
                // The host marks references it hands out with the top bit, but not the one it passes to a
                // turn. Without it a tenant's first actor is 0, which means an empty slot.
                let mark = constant(b,types::I64,i64::MIN);
                let myself = b.ins().bor(host.myself,mark);
                b.ins().atomic_store(MemFlagsData::trusted(),myself,at);
            }
            Input | Input64 => stack.push(frame.and_then(|f| f.input).ok_or("input")?),
            AtomicLoad => {
                let p = address(b,ptr,frame,stack.pop(),4,true,abi)?;
                stack.push(b.ins().atomic_load(types::I32,MemFlagsData::new(),p));
            }
            AtomicStore => {
                let value = stack.pop().ok_or("store")?;
                let p = address(b,ptr,frame,stack.pop(),4,true,abi)?;
                b.ins().atomic_store(MemFlagsData::new(),value,p);
            }
            AtomicRmw(update) => {
                let value = stack.pop().ok_or("update")?;
                let p = address(b,ptr,frame,stack.pop(),4,true,abi)?;
                let update = match update {
                    Rmw::Add => AtomicRmwOp::Add,
                    Rmw::And => AtomicRmwOp::And,
                    Rmw::Or => AtomicRmwOp::Or,
                    Rmw::Xor => AtomicRmwOp::Xor,
                    Rmw::Swap => AtomicRmwOp::Xchg,
                };
                stack.push(b.ins().atomic_rmw(types::I32,MemFlagsData::new(),update,p,value));
            }
            AtomicCas => {
                let new = stack.pop().ok_or("new value")?;
                let expected = stack.pop().ok_or("expected value")?;
                let p = address(b,ptr,frame,stack.pop(),4,true,abi)?;
                stack.push(b.ins().atomic_cas(MemFlagsData::new(),p,expected,new));
            }
            Store | Load => {
                let value = if matches!(op,Store) { Some(stack.pop().ok_or("store")?) } else { None };
                let p = address(b,ptr,frame,stack.pop(),4,false,abi)?;
                if let Some(v) = value { b.ins().store(MemFlagsData::new(),v,p,0); }
                else { stack.push(b.ins().load(types::I32,MemFlagsData::new(),p,0)); }
            }
            Const64(n) => stack.push(match i32::try_from(n) {
                Ok(_) => b.ins().iconst(types::I64,n),
                Err(_) => constant(b,types::I64,n),
            }),
            Binary64(op) => {
                let y = stack.pop().ok_or("rhs")?;
                let x = stack.pop().ok_or("lhs")?;
                stack.push(binary64(b,op,x,y,abi));
            }
            Get64(n) => stack.push(b.ins().stack_load(ptr,types::I64,frame.ok_or("frame")?.slots,n as i32*SLOT)),
            Set64(n) => {
                let v = stack.pop().ok_or("set")?;
                b.ins().stack_store(ptr,v,frame.ok_or("frame")?.slots,n as i32*SLOT);
            }
            Load64 => {
                let p = address(b,ptr,frame,stack.pop(),8,false,abi)?;
                stack.push(b.ins().load(types::I64,MemFlagsData::new(),p,0));
            }
            Store64 => {
                let v = stack.pop().ok_or("store")?;
                let p = address(b,ptr,frame,stack.pop(),8,false,abi)?;
                b.ins().store(MemFlagsData::new(),v,p,0);
            }
            Extend => {
                let v = in_register(b,stack.pop().ok_or("extend")?);
                stack.push(b.ins().sextend(types::I64,v));
            }
            Narrow => {
                let v = stack.pop().ok_or("narrow")?;
                let low = b.ins().ireduce(types::I32,v);
                let back = b.ins().sextend(types::I64,low);
                let lost = b.ins().icmp(CC::NotEqual,back,v);
                guard(b,lost,2,abi);
                stack.push(low);
            }
            Take => {
                let turn = frame.and_then(|f| f.turn).ok_or("turn")?;
                let size = stack.pop().ok_or("size")?;
                stack.push(turn.take(b,size,abi));
            }
            Used => stack.push(frame.and_then(|f| f.turn).ok_or("turn")?.get(b,USED)),
            Release => {
                let turn = frame.and_then(|f| f.turn).ok_or("turn")?;
                let less = stack.pop().ok_or("mark")?;
                let used = turn.get(b,USED);
                let more = b.ins().icmp(CC::UnsignedGreaterThan,less,used);
                let odd = b.ins().band_imm_s(less,7);
                let odd = b.ins().icmp_imm_s(CC::NotEqual,odd,0);
                let bad = b.ins().bor(more,odd);
                guard(b,bad,3,abi);
                turn.set(b,USED,less);
            }
            LoadByte => {
                let p = address(b,ptr,frame,stack.pop(),1,false,abi)?;
                let value = b.ins().load(types::I8,MemFlagsData::new(),p,0);
                stack.push(b.ins().uextend(types::I64,value));
            }
            StoreByte => {
                let value = stack.pop().ok_or("store")?;
                let p = address(b,ptr,frame,stack.pop(),1,false,abi)?;
                let value = b.ins().ireduce(types::I8,value);
                b.ins().store(MemFlagsData::new(),value,p,0);
            }
            Copy => {
                let turn = frame.and_then(|f| f.turn).ok_or("turn")?;
                let length = stack.pop().ok_or("length")?;
                let from = stack.pop().ok_or("source")?;
                let to = stack.pop().ok_or("destination")?;
                for at in [from, to] { let bad = turn.outside(b,at,length); guard(b,bad,3,abi); }
                turn.bulk.copy(b,turn.range(to),turn.range(from),length);
            }
            Compare => {
                let turn = frame.and_then(|f| f.turn).ok_or("turn")?;
                let length = stack.pop().ok_or("length")?;
                let right = stack.pop().ok_or("right")?;
                let left = stack.pop().ok_or("left")?;
                for at in [right, left] { let bad = turn.outside(b,at,length); guard(b,bad,3,abi); }
                let mask = constant(b,types::I64,turn.mask);
                let call = b.ins().call(turn.bulk.compare,&[turn.base,left,right,mask,length]);
                stack.push(b.inst_results(call)[0]);
            }
            Tail => stack.push(frame.and_then(|f| f.turn).ok_or("turn")?.tail),
            ReplyTail => {
                let turn = frame.and_then(|f| f.turn).ok_or("turn")?;
                let (at, length) = tail(b,turn,&mut stack,abi)?;
                let bytes = b.ins().iadd_imm_s(length,turn.reply);
                let bad = b.ins().icmp(CC::UnsignedGreaterThan,bytes,turn.capacity);
                guard(b,bad,5,abi);
                turn.set(b,REPLY,at);
                turn.set(b,REPLY + 8,length);
            }
            KeptGet(n) => {
                let (turn, host) = frame.and_then(|f| f.turn.zip(f.host)).ok_or("turn")?;
                stack.push(b.ins().load(types::I64,MemFlagsData::trusted(),host.instance,turn.kept + 8 * i32::from(n)));
            }
            KeptSet(n) => {
                let (turn, host) = frame.and_then(|f| f.turn.zip(f.host)).ok_or("turn")?;
                let value = stack.pop().ok_or("kept")?;
                b.ins().store(MemFlagsData::trusted(),value,host.instance,turn.kept + 8 * i32::from(n));
            }
            KeptTail => {
                let (turn, host) = frame.and_then(|f| f.turn.zip(f.host)).ok_or("turn")?;
                let about = b.ins().load(types::I64,MemFlagsData::trusted(),host.instance,turn.about);
                let low = constant(b,types::I64,i64::from(u32::MAX));
                let length = b.ins().band(about,low);
                let which = b.ins().ushr_imm_s(about,32);
                let at = turn.take(b,length,abi);
                let place = turn.place(b,which);
                turn.bulk.copy(b,turn.range(at),place,length);
                stack.extend([at, length]);
            }
            KeepTail => {
                let (turn, host) = frame.and_then(|f| f.turn.zip(f.host)).ok_or("turn")?;
                let (at, length) = tail(b,turn,&mut stack,abi)?;
                let bad = b.ins().icmp_imm_s(CC::UnsignedGreaterThan,length,turn.most);
                guard(b,bad,9,abi);
                // The place that the last commit does not use. It counts only once this turn commits.
                let which = turn.get(b,COMMITTED);
                let which = b.ins().ushr_imm_s(which,32);
                let which = b.ins().bxor_imm_s(which,1);
                let place = turn.place(b,which);
                turn.bulk.copy(b,place,turn.range(at),length);
                let which = b.ins().ishl_imm_s(which,32);
                let about = b.ins().bor(which,length);
                b.ins().store(MemFlagsData::trusted(),about,host.instance,turn.about);
            }
            Fail => {
                let always = b.ins().iconst(types::I32,1);
                guard(b,always,8,abi);
            }
        }
    }
    Ok(stack)
}

/// Runs `each` with every offset from 0 to `bytes` in steps of 8. Guests choose none of them.
fn words(b: &mut FunctionBuilder<'_>, bytes: u32, each: impl FnOnce(&mut FunctionBuilder<'_>, Value)) {
    if bytes == 0 { return; }
    let (next, done) = (b.create_block(), b.create_block());
    let at = b.append_block_param(next,types::I64);
    let zero = b.ins().iconst(types::I64,0);
    b.ins().jump(next,&[zero.into()]);
    b.switch_to_block(next);
    each(b,at);
    let after = b.ins().iadd_imm_s(at,8);
    let more = b.ins().icmp_imm_s(CC::UnsignedLessThan,after,i64::from(bytes));
    b.ins().brif(more,next,&[after.into()],done,&[]);
    b.switch_to_block(done);
}

fn copy(b: &mut FunctionBuilder<'_>, to: Value, from: Value, bytes: u32) {
    words(b,bytes,|b,at| {
        let (from, to) = (b.ins().iadd(from,at), b.ins().iadd(to,at));
        let word = b.ins().load(types::I64,MemFlagsData::new(),from,0);
        b.ins().store(MemFlagsData::new(),word,to,0);
    });
}

/// What a v7 actor keeps, outside the cage and right after its actor slots: a version, padding, and two
/// copies of its state. The version picks the copy in use. A kill can land anywhere, so a turn writes the
/// other copy and then has the host switch to it. Copy 0 is not written before the first switch, so an actor
/// starts with zeros. Turns that overlap keep nothing, and use the version only to commit their messages.
#[derive(Clone, Copy)]
struct Store { base: Value, memory: Value, instance: Value, kept: u32, slots: u32 }

/// Bytes before the first copy.
const COPIES: u32 = 8;

impl Store {
    fn bytes(kept: u32, slots: u32, parallel: bool) -> u32 { if parallel { COPIES } else { COPIES + 2 * (kept + slots) } }

    fn copy_of(&self, b: &mut FunctionBuilder<'_>, version: Value) -> Value {
        let which = b.ins().band_imm_s(version,1);
        let which = b.ins().uextend(types::I64,which);
        let offset = b.ins().imul_imm_s(which,i64::from(self.kept + self.slots));
        let first = b.ins().iadd_imm_s(self.base,i64::from(COPIES));
        b.ins().iadd(first,offset)
    }

    /// Loads what the last turn that finished kept, and gives its version.
    fn load(&self, b: &mut FunctionBuilder<'_>) -> Value {
        let version = b.ins().atomic_load(types::I32,MemFlagsData::trusted(),self.base);
        let from = self.copy_of(b,version);
        copy(b,self.memory,from,self.kept);
        let from = b.ins().iadd_imm_s(from,i64::from(self.kept));
        copy(b,self.instance,from,self.slots);
        version
    }

    /// Loads what was kept, and clears the rest of the memory if anything can have written it. A turn that failed may have left
    /// anything in the memory and in the slots, so each turn starts from here.
    fn begin(&self, b: &mut FunctionBuilder<'_>, memory: u32, clears: bool) -> Value {
        let version = self.load(b);
        if clears {
            let rest = b.ins().iadd_imm_s(self.memory,i64::from(self.kept));
            let zero = b.ins().iconst(types::I64,0);
            words(b,memory - self.kept,|b,at| {
                let to = b.ins().iadd(rest,at);
                b.ins().store(MemFlagsData::new(),zero,to,0);
            });
        }
        version
    }

    /// Writes the copy that is not in use, and gives the version that names it.
    fn write(&self, b: &mut FunctionBuilder<'_>, version: Value, fault: impl FnOnce(&mut FunctionBuilder<'_>)) -> Value {
        // 0 would mean that nothing was ever kept.
        let next = b.ins().iadd_imm_s(version,1);
        let two = b.ins().iconst(types::I32,2);
        let next = b.ins().select(next,next,two);
        #[cfg(feature = "commit-test")]
        let next = if matches!(FAULT.get(), Some((_, true))) { b.ins().iconst(types::I32,1) } else { next };
        let to = self.copy_of(b,next);
        let half = self.kept / 16 * 8;
        copy(b,to,self.memory,half);
        fault(b);
        let (rest, from) = (b.ins().iadd_imm_s(to,i64::from(half)), b.ins().iadd_imm_s(self.memory,i64::from(half)));
        copy(b,rest,from,self.kept - half);
        let to = b.ins().iadd_imm_s(to,i64::from(self.kept));
        copy(b,to,self.instance,self.slots);
        next
    }
}

#[cfg(feature = "commit-test")]
thread_local! { static FAULT: std::cell::Cell<Option<(i64, bool)>> = const { std::cell::Cell::new(None) }; }

/// Only for tests. A turn that gets the message `message` fails in the middle of its commit. With
/// `unsafe_commit` every turn also writes over the copy in use, which shows that a test can tell.
#[cfg(feature = "commit-test")]
pub fn compile_with_commit_fault(programs: &[&[u8]], message: i64, unsafe_commit: bool) -> Result<Vec<u8>, String> {
    FAULT.set(Some((message, unsafe_commit)));
    let module = compile_tenant_module(programs);
    FAULT.set(None);
    module
}

/// `ORES_VM_GUEST_ABI_VERSION` this module targets, from atto-source.llvm `TenantVmGuestAbi.h`.
pub const TENANT_GUEST_ABI: u32 = 4;
/// Follows guest memory. A masked access may touch eight of these; 16 keeps the runtime's alignment.
const TENANT_PADDING_BYTES: u32 = 16;
const TENANT_SCRATCH_BYTES: u32 = 64;
/// From v8 on. Two times the longest message, which has 16 words after its first eight bytes, in a multiple of 16.
const TENANT_WORDS_SCRATCH_BYTES: u32 = 2 * (8 + 8 * WORDS as u32).next_multiple_of(16);
/// Largest stack frame a turn may have. It must stay well below the host's 1 MiB stack guard, so that no
/// frame can reach past the guard.
const TENANT_FRAME_BYTES: u32 = 64 << 10;
const RESTARTABLE: u32 = 1;
/// Turns of one actor may overlap. A host that cannot do that refuses the module.
const CONCURRENT: u32 = 2;
/// What a turn sends, spawns and stops counts once it commits. All of v7 does that.
const COMMITS: u32 = 4;

/// Marks the artifact key in a compiled tenant module. The 32-byte key follows it.
pub const ARTIFACT_MARK: &[u8; 16] = b"ATTO-ARTIFACT-1\0";

/// Key of the module that `compile_tenant_module` builds from these programs here.
///
/// It covers every program byte and its position, this compiler and its dependencies, the target and
/// its CPU features, the guest ABI and the fixed sizes. A host works out the key from the tenant's
/// programs and refuses a library that carries another one, so a stale or swapped library is caught.
/// The key is not a signature. A library that something else could have written also needs a digest
/// or signature that the host trusts.
pub fn tenant_artifact_key(programs: &[&[u8]]) -> Result<[u8; 32], String> {
    Ok(artifact_key(programs, object(true)?.isa()))
}

fn artifact_key(programs: &[&[u8]], isa: &dyn cranelift_codegen::isa::TargetIsa) -> [u8; 32] {
    let mut hash = Sha256::new();
    // Each part is preceded by its length, so no two lists of parts run together.
    let mut part = |bytes: &[u8]| { hash.update((bytes.len() as u64).to_le_bytes()); hash.update(bytes); };
    part(ARTIFACT_MARK);
    part(include_bytes!("lib.rs"));
    part(include_bytes!("../Cargo.toml")); // pins the validator
    part(cranelift_codegen::VERSION.as_bytes());
    part(isa.triple().to_string().as_bytes());
    part(isa.flags().to_string().as_bytes());
    for flag in isa.isa_flags() { part(flag.to_string().as_bytes()); }
    for n in [TENANT_GUEST_ABI, TENANT_PADDING_BYTES, TENANT_SCRATCH_BYTES, TENANT_WORDS_SCRATCH_BYTES, TENANT_FRAME_BYTES, ACTOR_SLOTS] { part(&n.to_le_bytes()); }
    part(&(programs.len() as u64).to_le_bytes());
    for program in programs { part(program); }
    #[cfg(feature = "commit-test")]
    part(format!("{:?}", FAULT.get()).as_bytes());
    hash.finalize().into()
}

#[cfg(not(feature = "commit-test"))]
fn commit_fault(_: &mut FunctionBuilder<'_>, _: Value, _: Abi) {}
#[cfg(feature = "commit-test")]
fn commit_fault(b: &mut FunctionBuilder<'_>, word: Value, abi: Abi) {
    let Some((message, _)) = FAULT.get() else { return };
    let hit = b.ins().icmp_imm_s(CC::Equal,word,message);
    guard(b,hit,8,abi);
}

fn define(module: &mut ObjectModule, ctx: &mut cranelift_codegen::Context, id: FuncId) -> Result<(), String> {
    module.define_function(id, ctx).map_err(|e| e.to_string())?;
    // Everything between the stack pointer and the saved frame pointer. A frame of unknown size is refused.
    let frame = ctx.compiled_code().ok_or("no code")?.buffer.frame_layout().ok_or("no frame layout")?;
    if frame.frame_to_fp_offset > TENANT_FRAME_BYTES { return Err("stack frame too large".into()); }
    Ok(())
}

/// v9. Room for the longest message with a tail as large as the memory. A turn has this much for what it gets, the same for what it
/// sends and for its reply, and then its memory. A masked access of eight bytes may end seven bytes behind a tail of full size.
fn tail_room(memory: u32) -> u32 { (8 + 8 * WORDS as u32).next_multiple_of(16) + memory }

/// Writes the `OresVmGuestKind` of a program, apart from the address of its turn.
fn kind_row(kinds: &mut [u8], i: usize, program: &Program, slots: u32) {
    let flags = RESTARTABLE | if program.parallel { CONCURRENT } else { 0 } | if program.commits { COMMITS } else { 0 };
    let started = Started::of(program, slots);
    let tails = program.words.as_ref().and_then(|words| words.tails);
    let in_memory = if tails.is_some() { 0 } else { program.kept };
    let stored = if program.commits { Store::bytes(in_memory,started.kept,program.parallel) + tails.map_or(0,|tails| Places::of(tails).bytes) } else { 0 };
    let scratch = match (tails, &program.words) {
        (Some(_), _) => 2 * tail_room(program.memory) + program.memory + TENANT_PADDING_BYTES,
        (None, Some(_)) => TENANT_WORDS_SCRATCH_BYTES,
        (None, None) => TENANT_SCRATCH_BYTES,
    };
    let state = if tails.is_some() { 0 } else { program.memory + TENANT_PADDING_BYTES };
    // turn, state, heap, scratch, instance, stored, flags
    for (field, value) in [state, 0, scratch, started.instance, stored, flags].into_iter().enumerate() {
        let at = i * 32 + 8 + field * 4;
        kinds[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }
}

/// Where v9 stores tails, after the two copies of the other state: two places for the kept one, and one for that of the start
/// arguments. Each has eight bytes more than it may use.
struct Places { start: u32, bytes: u32 }
impl Places {
    fn of(tails: Tails) -> Places {
        let place = |log2: Option<u8>| log2.map_or(0,|n| (1 << n) + 8);
        let start = 2 * place(tails.kept);
        Places { start, bytes: start + place(tails.start) }
    }
}

/// Where the instance of an actor has what it keeps, after the actor slots. `kept` bytes of the instance are part of the state: the
/// slots, the arguments of the start step, the length of their tail, a word that is 1 once the step has succeeded, and from v9 on the
/// kept words and one about the kept tail. That one has the length below and the place above. The word at `begun` is not part of
/// it: it is 1 once the step has run since the last restart.
struct Started { arguments: u32, tail: u32, done: u32, words: u32, about: u32, begun: u32, kept: u32, instance: u32 }

impl Started {
    fn of(program: &Program, slots: u32) -> Started {
        let tails = program.words.as_ref().and_then(|words| words.tails);
        let start = program.words.as_ref().and_then(|words| words.start.as_ref());
        let mut next = slots;
        let mut place = |bytes| { let at = next; next += bytes; at };
        let arguments = place(start.map_or(0,|start| 8 * u32::from(start.arguments.words)));
        let tail = place(if tails.is_some_and(|tails| tails.start.is_some()) { 8 } else { 0 });
        let done = place(if start.is_some() { 8 } else { 0 });
        let words = place(if tails.is_some() { program.kept } else { 0 });
        let about = place(if tails.is_some_and(|tails| tails.kept.is_some()) { 8 } else { 0 });
        let begun = place(if start.is_some() { 8 } else { 0 });
        Started { arguments, tail, done, words, about, begun, kept: begun, instance: next }
    }
}

/// The parameters of an `OresVmGuestTurn`.
#[derive(Clone, Copy)]
struct Turn {
    api: Value, instance: Value, cage: Value, myself: Value, state: Value, input: Value, input_length: Value, output: Value, capacity: Value,
}

/// A turn of a v8 program. An actor with a start step gets its arguments as its first message. They are kept before the step
/// runs, so that it can run again with them after a restart. That happens before the next message, in the same turn.
fn words_turn(b: &mut FunctionBuilder<'_>, module: &ObjectModule, program: &Program, declared: &Words, turn: Turn, slot_bytes: u32, bulk: Option<Bulk>) -> Result<(), String> {
    let ptr = types::I64;
    let mut at = |offset| { let wide = b.ins().uextend(ptr,offset); b.ins().iadd(turn.cage,wide) };
    // These three offsets come from the host, not the guest.
    let (memory, input, output_ptr) = (at(turn.state), at(turn.input), at(turn.output));
    // Checked first, so that a turn that has committed can reply. Messages are sent from here too.
    let start = declared.start.as_ref();
    let sends = program.steps.iter().chain(start.map_or(&[][..],|start| &start.steps)).filter_map(|step| match step {
        Step::SendWords(shape) | Step::SpawnWords(_, shape) => Some(shape.bytes()),
        _ => None,
    });
    let room = sends.chain([8 * u32::from(declared.reply)]).max().unwrap_or(0);
    let short = b.ins().icmp_imm_s(CC::UnsignedLessThan,turn.capacity,i64::from(room));
    guard(b,short,5,Abi::Tenant);
    let tails = declared.tails.zip(bulk);
    if tails.is_some() {
        // Before anything else, because what this turn sends comes right after it.
        let long = b.ins().icmp_imm_s(CC::UnsignedGreaterThan,turn.input_length,i64::from(tail_room(program.memory)));
        guard(b,long,4,Abi::Tenant);
    }

    let host = Host::new(b,module,turn.api,turn.instance,turn.myself,turn.output,output_ptr);
    let started = Started::of(program,slot_bytes);
    let failed = b.create_block();
    let abi = Abi::Restart(failed);
    let store = Store {
        base: b.ins().iadd_imm_s(turn.instance,i64::from(started.instance)), memory, instance: turn.instance,
        kept: if tails.is_some() { 0 } else { program.kept }, slots: started.kept,
    };
    let locals = slots(b,if tails.is_some() { declared.locals } else { 1024 });
    let input_length = b.ins().uextend(ptr,turn.input_length);
    let given = b.ins().iadd_imm_s(input_length,-i64::from(declared.message.bytes()));
    // The memory of a v9 turn and where tails are stored. It starts with the tail of this turn's message.
    let places = tails.map(|(tails, _)| (Places::of(tails), b.ins().iadd_imm_s(store.base,i64::from(Store::bytes(0,started.kept,program.parallel)))));
    let own = tails.map(|(tails, bulk)| TurnMemory {
        base: b.ins().iadd_imm_s(input,2 * i64::from(tail_room(program.memory))), mask: i64::from(program.memory - 1),
        state: b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot,32,3)),
        tail: if tails.message { given } else { b.ins().iconst(ptr,0) },
        capacity: b.ins().uextend(ptr,turn.capacity), reply: 8 * i64::from(declared.reply),
        kept: started.words as i32, about: started.about as i32,
        places: places.as_ref().map_or(store.base,|(_, at)| *at), most: tails.kept.map_or(0,|n| 1 << n), bulk,
    });
    let frame = |words, first, turn: Option<TurnMemory>| Frame {
        memory: Memory::Base(memory), size: program.memory, mask: i64::from(program.memory - 1), slots: locals, input: None,
        words: Some((words, first)), host: Some(host), turn,
    };
    let clears = tails.is_none() && program.steps.iter().chain(start.map_or(&[][..],|start| &start.steps)).any(Step::writes_memory);
    let commit = |b: &mut FunctionBuilder<'_>, version: Option<Value>, fault: &dyn Fn(&mut FunctionBuilder<'_>)| {
        let next = match version { Some(version) => store.write(b,version,fault), None => b.ins().iconst(types::I32,1) };
        let at = b.ins().iconst(types::I32,0);
        host_call(b,host,host.commit,COMMIT,&[at,next]);
    };
    // The length first, because a shorter input has no such words.
    let expect = |b: &mut FunctionBuilder<'_>, shape: Shape, start: bool, most: Option<u32>| {
        // With a tail it may be longer, up to `most` bytes. A shorter one wraps to a very large number.
        let more = b.ins().iadd_imm_s(input_length,-i64::from(shape.bytes()));
        let wrong = b.ins().icmp_imm_s(CC::UnsignedGreaterThan,more,i64::from(most.unwrap_or(0)));
        guard(b,wrong,4,Abi::Tenant);
        let header = b.ins().load(types::I64,MemFlagsData::new(),input,0);
        let expected = constant(b,types::I64,(shape.header(start) | if most.is_some() { TAIL_BIT } else { 0 }) as i64);
        let wrong = b.ins().icmp(CC::NotEqual,header,expected);
        guard(b,wrong,4,Abi::Tenant);
    };
    let fault = |b: &mut FunctionBuilder<'_>, shape: Shape, words: Value| {
        if cfg!(feature = "commit-test") && shape.words > 0 && !shape.is_actor(0) {
            let word = b.ins().load(types::I64,MemFlagsData::new(),words,0);
            commit_fault(b,word,abi);
        }
    };

    let ordinary = b.create_block();
    if let Some(start) = start {
        let (arrive, again, begin) = (b.create_block(), b.create_block(), b.create_block());
        // Whether this turn's message is the arguments.
        let arrived = b.append_block_param(begin,types::I32);
        let (yes, no) = (b.ins().iconst(types::I32,1), b.ins().iconst(types::I32,0));
        let most = tails.and_then(|(tails, _)| tails.start).map(|n| 1 << n);
        // What the start step gets as its tail, and where that is stored.
        let stored = own.zip(most).map(|(own, most)| {
            let at = places.as_ref().map_or(0,|(places, _)| places.start);
            let zero = b.ins().iconst(ptr,0);
            (own, Range { base: b.ins().iadd_imm_s(own.places,i64::from(at)), at: zero, mask: i64::from(most) - 1 })
        });
        let version = b.ins().atomic_load(types::I32,MemFlagsData::trusted(),store.base);
        b.ins().brif(version,again,&[],arrive,&[]);

        b.switch_to_block(arrive);
        expect(b,start.arguments,true,most);
        let version = store.begin(b,program.memory,clears);
        let arguments = b.ins().iadd_imm_s(turn.instance,i64::from(started.arguments));
        let words = b.ins().iadd_imm_s(input,8);
        copy(b,arguments,words,8 * u32::from(start.arguments.words));
        if let Some((own, place)) = stored {
            let length = b.ins().iadd_imm_s(input_length,-i64::from(start.arguments.bytes()));
            let base = b.ins().iadd_imm_s(input,i64::from(start.arguments.bytes()));
            own.bulk.copy(b,place,Range { base, at: place.at, mask: own.mask },length);
            b.ins().store(MemFlagsData::trusted(),length,turn.instance,started.tail as i32);
        }
        commit(b,Some(version),&|_| {});
        b.ins().jump(begin,&[yes.into()]);

        b.switch_to_block(again);
        let begun = b.ins().load(types::I32,MemFlagsData::trusted(),turn.instance,started.begun as i32);
        b.ins().brif(begun,ordinary,&[],begin,&[no.into()]);

        b.switch_to_block(begin);
        let version = store.begin(b,program.memory,clears);
        let arguments = b.ins().iadd_imm_s(turn.instance,i64::from(started.arguments));
        let done = b.ins().load(types::I32,MemFlagsData::trusted(),turn.instance,started.done as i32);
        let first = b.ins().icmp_imm_s(CC::Equal,done,0);
        let first = b.ins().uextend(types::I32,first);
        let own = own.map(|own| {
            let zero = b.ins().iconst(ptr,0);
            let (tail, from) = match stored {
                Some((_, place)) => (b.ins().load(ptr,MemFlagsData::trusted(),turn.instance,started.tail as i32), place),
                None => (zero, own.range(zero)),
            };
            let own = TurnMemory { tail, ..own };
            own.begin(b,host,from);
            own
        });
        if !body(b,ptr,&start.steps,Some(frame(arguments,Some(first),own)),abi)?.is_empty() { return Err("result of the start step".into()); }
        let one = b.ins().iconst(types::I64,1);
        b.ins().store(MemFlagsData::trusted(),one,turn.instance,started.done as i32);
        commit(b,Some(version),&|b| fault(b,start.arguments,arguments));
        b.ins().store(MemFlagsData::trusted(),one,turn.instance,started.begun as i32);
        let started = b.create_block();
        b.ins().brif(arrived,started,&[],ordinary,&[]);
        b.switch_to_block(started);
        let nothing = b.ins().iconst(types::I64,0);
        b.ins().return_(&[nothing]);
    } else {
        b.ins().jump(ordinary,&[]);
    }

    b.switch_to_block(ordinary);
    expect(b,declared.message,false,tails.filter(|(tails, _)| tails.message).map(|_| program.memory));
    let version = (!program.parallel).then(|| store.begin(b,program.memory,clears));
    let words = b.ins().iadd_imm_s(input,8);
    if let Some(own) = own {
        let base = b.ins().iadd_imm_s(input,i64::from(declared.message.bytes()));
        let at = b.ins().iconst(ptr,0);
        own.begin(b,host,Range { base, at, mask: own.mask });
    }
    let reply = body(b,ptr,&program.steps,Some(frame(words,None,own)),abi)?;
    if reply.len() != usize::from(declared.reply) { return Err("reply".into()); }
    commit(b,version,&|b| fault(b,declared.message,words));
    for (n, word) in reply.iter().enumerate() { b.ins().store(MemFlagsData::new(),*word,output_ptr,8 * n as i32); }
    let mut length = b.ins().iconst(types::I64,8 * reply.len() as i64);
    if let Some(own) = own.filter(|_| tails.is_some_and(|(tails, _)| tails.reply)) {
        let (from, tail) = (own.get(b,REPLY), own.get(b,REPLY + 8));
        let base = b.ins().iadd_imm_s(output_ptr,own.reply);
        let at = b.ins().iconst(ptr,0);
        own.bulk.copy(b,Range { base, at, mask: own.mask },own.range(from),tail);
        length = b.ins().iadd_imm_s(tail,own.reply);
    }
    b.ins().return_(&[length]);

    b.switch_to_block(failed);
    host_call(b,host,host.trap,TRAP,&[]);
    // The host does not come back. If it did, this would still be an error, and nothing was committed.
    let code = b.ins().iconst(types::I64,-8);
    b.ins().return_(&[code]);
    Ok(())
}

/// Compile v3 to v9 programs into one tenant VM guest module. Program `i` becomes actor kind `i`.
///
/// The object exports `ores_vm_guest_module`. Guest memory is the actor's own state region inside
/// the tenant's cage, so it persists between turns and is private to that actor. Each turn takes
/// a four-byte input and replies with the four-byte result. v7 also has messages and replies of eight bytes. v3 and v4 find the input at offset 0 and
/// later programs ask for it. A trap returns the negated status: -1 zero divisor, -2 signed overflow, -3 bounds,
/// -4 input of another length than the message type, -5 no room to reply, -6 misaligned atomic, -7 actor slot out of
/// range, -8 a failure the program asked for or a wrong shift count. Up to v6, stores made before a trap remain.
/// A v7 turn that traps leaves nothing of what it did, and the host restarts the actor, so there only -4 and -5
/// come back. What the other turns keep is described in atto-assembly `spec/v7-actors.md`. v8 has messages of several words and
/// a start step, described in `spec/v8-words.md`. Its replies are the words alone. v9 gives each turn its own memory, in the area that
/// the host sets aside for what a turn gets and replies, and adds tails. See `spec/v9-memory.md`.
///
/// Turns of one v5 to v8 actor may overlap unless the module asks for serial turns. They share memory and
/// actor slots. Each has its own input, locals and reply.
///
/// A v4 or later program may loop forever, so the host must be able to interrupt a turn, as `TenantVm`
/// does. It names actors by slot. The references are in the actor's instance memory, outside the
/// cage, where no guest load or store can reach them.
///
/// Every program is validated here. The object also exports `atto_artifact_key`, which holds
/// [`ARTIFACT_MARK`] and the [`tenant_artifact_key`] of these programs. The host must check it before
/// it loads the linked library.
pub fn compile_tenant_module(programs: &[&[u8]]) -> Result<Vec<u8>, String> {
    if !(1..=64).contains(&programs.len()) { return Err("program count".into()); }
    if cfg!(target_endian="big") { return Err("little endian required".into()); }
    let mut module = object(true)?;
    let key = artifact_key(programs, module.isa());
    let config = module.target_config();
    let ptr = config.pointer_type();
    if ptr != types::I64 { return Err("tenant cages require a 64-bit target".into()); }
    let mut kinds = vec![0u8; programs.len() * 32];
    let mut turns = Vec::new();
    let mut fbctx = FunctionBuilderContext::new();
    let planned = programs.iter().map(|bytes| Ok(match bytes.get(4) {
            Some(&3) => Program {
                memory: 256, parallel: false, message: Width::I32, reply: Width::I32, commits: false, kept: 0, steps: plan(bytes)?, words: None,
            },
            Some(4..=9) => structured::plan_tenant(bytes)?,
            _ => return Err("tenant programs must be v3 to v9".into()),
    })).collect::<Result<Vec<Program>, String>>()?;
    let tails = |program: &Program| program.words.as_ref().and_then(|words| words.tails);
    let bulk = if planned.iter().any(|program| tails(program).is_some()) { Some(Bulk::define(&mut module,&mut fbctx)?) } else { None };
    for (i, (bytes, program)) in programs.iter().zip(&planned).enumerate() {
        let start = program.words.as_ref().and_then(|words| words.start.as_ref());
        let steps = || program.steps.iter().chain(start.map_or(&[][..],|start| &start.steps));
        // An actor with a start step has to get its arguments, and no other can take them.
        for step in steps() {
            let (kind, given) = match step { 
                Step::Spawn(kind) => (kind, None),
                Step::SpawnWords(kind, shape) => (kind, Some((*shape, None))),
                Step::SpawnTail(kind, most, shape) => (kind, Some((*shape, Some(*most)))),
                _ => continue,
            };
            let kind = planned.get(usize::from(*kind)).ok_or("spawn of an unknown kind")?;
            let wanted = kind.words.as_ref().and_then(|words| words.start.as_ref()).map(|start| (start.arguments, tails(kind).and_then(|tails| tails.start)));
            if given != wanted { return Err("spawn with other arguments than the start step takes".into()); }
        }
        let calls = steps().any(Step::uses_slots);
        let instance = if calls { ACTOR_SLOTS * 8 } else { 0 };
        let mut ctx = module.make_context();
        // host, instance, cage, self, state, input, input_length, output, output_capacity
        for ty in [ptr, ptr, ptr, types::I64, types::I32, types::I32, types::I32, types::I32, types::I32] {
            ctx.func.signature.params.push(AbiParam::new(ty));
        }
        ctx.func.signature.returns.push(AbiParam::new(types::I64));
        let id = module.declare_function(&format!("atto_turn_{i}"), Linkage::Local, &ctx.func.signature).map_err(|e| e.to_string())?;
        {
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            let params = b.block_params(entry).to_vec();
            let (cage, state, input, input_length, output, capacity) = (params[2], params[4], params[5], params[6], params[7], params[8]);
            if let Some(words) = &program.words {
                let turn = Turn {
                    api: params[0], instance: params[1], cage, myself: params[3], state, input, input_length, output, capacity,
                };
                let bulk = bulk.map(|ids| {
                    let [copy, compare, clear] = ids.map(|id| module.declare_func_in_func(id,b.func));
                    Bulk { copy, compare, clear }
                });
                words_turn(&mut b, &module, program, words, turn, instance, bulk)?;
                b.seal_all_blocks();
                b.finalize(config);
                define(&mut module, &mut ctx, id)?;
                kind_row(&mut kinds, i, program, instance);
                turns.push(id);
                continue;
            }
            let wrong = b.ins().icmp_imm_s(CC::NotEqual,input_length,i64::from(program.message.bytes()));
            guard(&mut b,wrong,4,Abi::Tenant);
            // Messages are sent from here too. Checked first, so that a turn that has committed can reply.
            let wide = program.reply == Width::I64 || program.steps.iter().any(|s| matches!(s, Step::Send64));
            let short = b.ins().icmp_imm_s(CC::UnsignedLessThan,capacity,if wide { 8 } else { 4 });
            guard(&mut b,short,5,Abi::Tenant);
            // These three offsets come from the host, not the guest.
            let mut at = |offset| { let wide = b.ins().uextend(ptr,offset); b.ins().iadd(cage,wide) };
            let (memory, input, output_ptr) = (at(state), at(input), at(output));
            let message = match program.message { Width::I32 => types::I32, Width::I64 => types::I64 };
            let word = b.ins().load(message,MemFlagsData::new(),input,0);
            // From v5 on, programs ask for their input. Memory is shared by turns that overlap.
            let asks = bytes[4] >= 5;
            if !asks { b.ins().store(MemFlagsData::new(),word,memory,0); }
            let host = (calls || program.commits).then(|| Host::new(&mut b,&module,params[0],params[1],params[3],output,output_ptr));
            let frame = Frame {
                memory: Memory::Base(memory), size: program.memory,
                mask: i64::from(program.memory - 1), slots: slots(&mut b,256),
                input: asks.then_some(word), words: None, host, turn: None,
            };
            let store = Store {
                base: b.ins().iadd_imm_s(params[1],i64::from(instance)), memory, instance: params[1], kept: program.kept, slots: instance,
            };
            // Only a serial actor has a version of its own to go on from.
            let clears = program.steps.iter().any(Step::writes_memory);
            let version = (program.commits && !program.parallel).then(|| store.begin(&mut b,program.memory,clears));
            let failed = b.create_block();
            let abi = if program.commits { Abi::Restart(failed) } else { Abi::Tenant };
            let result = one(body(&mut b, ptr, &program.steps, Some(frame), abi)?)?;
            if let (true, Some(host)) = (program.commits, host) {
                let next = match version {
                    Some(version) => store.write(&mut b,version,|b| commit_fault(b,word,abi)),
                    None => b.ins().iconst(types::I32,1),
                };
                let at = b.ins().iconst(types::I32,0);
                host_call(&mut b,host,host.commit,COMMIT,&[at,next]);
            }
            b.ins().store(MemFlagsData::new(),result,output_ptr,0);
            let length = b.ins().iconst(types::I64,i64::from(program.reply.bytes()));
            b.ins().return_(&[length]);
            b.switch_to_block(failed);
            if let (true, Some(host)) = (program.commits, host) { host_call(&mut b,host,host.trap,TRAP,&[]); }
            // The host does not come back. If it did, this would still be an error, and nothing was committed.
            let code = b.ins().iconst(types::I64,-8);
            b.ins().return_(&[code]);
            b.seal_all_blocks();
            b.finalize(config);
        }
        define(&mut module, &mut ctx, id)?;
        kind_row(&mut kinds, i, program, instance);
        turns.push(id);
    }
    let table = module.declare_data("atto_kinds", Linkage::Local, false, false).map_err(|e| e.to_string())?;
    let mut data = DataDescription::new();
    data.define(kinds.into_boxed_slice());
    data.set_align(8);
    for (i, id) in turns.into_iter().enumerate() {
        let turn = module.declare_func_in_data(id, &mut data);
        data.write_function_addr(i as u32 * 32, turn);
    }
    module.define_data(table, &data).map_err(|e| e.to_string())?;
    // OresVmGuestModule: abi_version, kind_count, kinds
    let header = module.declare_data("ores_vm_guest_module", Linkage::Export, false, false).map_err(|e| e.to_string())?;
    let mut data = DataDescription::new();
    let mut raw = Vec::with_capacity(16);
    raw.extend(TENANT_GUEST_ABI.to_le_bytes());
    raw.extend((programs.len() as u32).to_le_bytes());
    raw.extend([0; 8]);
    data.define(raw.into_boxed_slice());
    data.set_align(8);
    let kinds = module.declare_data_in_data(table, &mut data);
    data.write_data_addr(8, kinds, 0);
    module.define_data(header, &data).map_err(|e| e.to_string())?;
    let receipt = module.declare_data("atto_artifact_key", Linkage::Export, false, false).map_err(|e| e.to_string())?;
    let mut data = DataDescription::new();
    data.define([&ARTIFACT_MARK[..], &key].concat().into_boxed_slice());
    module.define_data(receipt, &data).map_err(|e| e.to_string())?;
    module.finish().emit().map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn rejects_invalid() { assert!(compile(b"ATAB\0\x02\xff").is_err()); }
}

#[test]
fn deployment_limits() {
    let module = b"ATAB\x03\x01\0\0\x01\0\x01\0\0\0\0\x30\xff";
    for limit in [0, 3, 4, 128, 256, 257, u32::MAX] {
        assert_eq!(compile_with_limit(module, limit).is_ok(), (4..=256).contains(&limit));
    }
}
