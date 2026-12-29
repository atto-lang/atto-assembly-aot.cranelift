#![forbid(unsafe_code)]
use cranelift_codegen::{ir::{types, InstBuilder}, settings};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Module, Linkage};
use cranelift_object::{ObjectBuilder, ObjectModule};

/// Compile a validated v0 module into a host-native relocatable object.
pub fn compile(bytes: &[u8]) -> Result<Vec<u8>, String> {
    atto_assembly_validator::validate(bytes).map_err(str::to_owned)?;
    let ops = atto_assembly::decode(bytes).map_err(str::to_owned)?;
    let isa = cranelift_native::builder().map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder())).map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(ObjectBuilder::new(isa, "atto", cranelift_module::default_libcall_names()).map_err(|e| e.to_string())?);
    let mut ctx = module.make_context();
    ctx.func.signature.returns.push(cranelift_codegen::ir::AbiParam::new(types::I32));
    let id = module.declare_function("atto_entry", Linkage::Export, &ctx.func.signature).map_err(|e| e.to_string())?;
    let mut fbctx = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
        let block = b.create_block();
        b.switch_to_block(block);
        b.seal_block(block);
        let mut stack = Vec::new();
        for op in ops {
            match op {
                atto_assembly::Op::Const(n) => stack.push(b.ins().iconst(types::I32, i64::from(n))),
                op @ (atto_assembly::Op::Add | atto_assembly::Op::Sub | atto_assembly::Op::Mul | atto_assembly::Op::And | atto_assembly::Op::Or | atto_assembly::Op::Xor) => {
                    let rhs = stack.pop().ok_or("underflow")?;
                    let lhs = stack.pop().ok_or("underflow")?;
                    use atto_assembly::Op;
                    stack.push(match op {
                        Op::Add => b.ins().iadd(lhs,rhs), Op::Sub => b.ins().isub(lhs,rhs),
                        Op::Mul => b.ins().imul(lhs,rhs), Op::And => b.ins().band(lhs,rhs),
                        Op::Or => b.ins().bor(lhs,rhs), Op::Xor => b.ins().bxor(lhs,rhs),
                        _ => return Err("opcode".into()),
                    });
                }
                atto_assembly::Op::Return => {
                    let v = stack.pop().ok_or("missing result")?;
                    b.ins().return_(&[v]);
                }
            }
        }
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
