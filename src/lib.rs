#![forbid(unsafe_code)]
use cranelift_codegen::{ir::{types, InstBuilder}, settings};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Module, Linkage};
use cranelift_object::{ObjectBuilder, ObjectModule};

use atto_assembly_validator::structured::{self, Step};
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

use cranelift_codegen::ir::{condcodes::IntCC as CC, AbiParam, MemFlags, StackSlotData, StackSlotKind, Value};

fn guard(b: &mut FunctionBuilder<'_>, bad: Value, status: i64) {
    let fail = b.create_block();
    let ok = b.create_block();
    b.ins().brif(bad, fail, &[], ok, &[]);
    b.switch_to_block(fail);
    let code = b.ins().iconst(types::I32, status);
    b.ins().return_(&[code]);
    b.switch_to_block(ok);
}

fn binary(b: &mut FunctionBuilder<'_>, n: u8, x: Value, y: Value) -> Result<Value,String> {
    if (8..=11).contains(&n) {
        let zero = b.ins().icmp_imm(CC::Equal,y,0);
        guard(b,zero,1);
        if n == 8 {
            let min = b.ins().icmp_imm(CC::Equal,x,i32::MIN as i64);
            let neg = b.ins().icmp_imm(CC::Equal,y,-1);
            let overflow = b.ins().band(min,neg);
            guard(b,overflow,2);
        }
    }
    let y = if (12..=16).contains(&n) { b.ins().band_imm(y,31) } else { y };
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

pub fn compile(bytes: &[u8]) -> Result<Vec<u8>, String> {
    compile_with_limit(bytes, 256)
}

/// Trusted deployment policy may restrict the accessible prefix of v3 memory.
/// The physical stack allocation is 260 bytes: 256 guest bytes plus padding that a masked
/// four-byte access may touch during misspeculation. Charge the full allocation.
/// Cache artifacts by both module identity and limit.
pub fn compile_with_limit(bytes: &[u8], limit: u32) -> Result<Vec<u8>, String> {
    if !(4..=256).contains(&limit) { return Err("invalid memory limit".into()); }
    let max_offset = limit - 4;
    use Step::*;
    let steps = plan(bytes)?;
    let checked = bytes[4] >= 2;
    if cfg!(target_endian="big") && bytes[4] == 3 { return Err("little endian required".into()); }
    let isa = cranelift_native::builder().map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder())).map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(ObjectBuilder::new(isa, "atto", cranelift_module::default_libcall_names()).map_err(|e| e.to_string())?);
    let mut ctx = module.make_context();
    ctx.func.signature.returns.push(cranelift_codegen::ir::AbiParam::new(types::I32));

    let ptr = module.target_config().pointer_type();
    if checked { ctx.func.signature.params.push(AbiParam::new(ptr)); }
    let symbol = if checked { "atto_entry_checked" } else { "atto_entry" };
    let id = module.declare_function(symbol, Linkage::Export, &ctx.func.signature).map_err(|e| e.to_string())?;
    let mut fbctx = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let mut blocks = Vec::new();
        let mut stack = Vec::new();
        let frame = if bytes[4] == 3 {
            let mem = b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot,260,2));
            let slots = b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot,1024,2));
            let zero = b.ins().iconst(types::I32,0);
            for i in 0..65 { b.ins().stack_store(zero,mem,i*4); }
            Some((mem,slots))
        } else { None };
        for op in steps {
            match op {
                Const(n) => stack.push(b.ins().iconst(types::I32,n as i64)),
                Binary(n) => {
                    let y = stack.pop().ok_or("rhs")?;
                    let x = stack.pop().ok_or("lhs")?;
                    stack.push(binary(&mut b,n,x,y)?);
                }
                Get(n) => stack.push(b.ins().stack_load(types::I32,frame.ok_or("frame")?.1,n as i32*4)),
                Set(n) => {
                    let v = stack.pop().ok_or("set")?;
                    b.ins().stack_store(v,frame.ok_or("frame")?.1,n as i32*4);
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
                Store | Load => {
                    let value = if matches!(op,Store) { Some(stack.pop().ok_or("store")?) } else { None };
                    let addr = stack.pop().ok_or("addr")?;
                    let bad = b.ins().icmp_imm(CC::UnsignedGreaterThan,addr,i64::from(max_offset));
                    guard(&mut b,bad,3);
                    // The branch alone can be mispredicted. Masking keeps even a speculative
                    // access inside the 260-byte frame region.
                    let addr = b.ins().band_imm(addr,255);
                    let base = b.ins().stack_addr(ptr,frame.ok_or("memory")?.0,0);
                    let offset = if ptr == types::I32 { addr } else { b.ins().uextend(ptr,addr) };
                    let p = b.ins().iadd(base,offset);
                    if let Some(v) = value { b.ins().store(MemFlags::new(),v,p,0); }
                    else { stack.push(b.ins().load(types::I32,MemFlags::new(),p,0)); }
                }
            }
        }
        let [result] = stack.as_slice() else { return Err("result".into()); };
        if checked {
            let out = b.block_params(entry)[0];
            b.ins().store(MemFlags::new(),*result,out,0);
            let zero = b.ins().iconst(types::I32,0);
            b.ins().return_(&[zero]);
        } else { b.ins().return_(&[*result]); }
        b.seal_all_blocks();
        b.finalize();
    }
    module.define_function(id, &mut ctx).map_err(|e| e.to_string())?;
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
