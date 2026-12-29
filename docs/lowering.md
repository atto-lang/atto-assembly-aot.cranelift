# Cranelift v0 lowering plan
Accept only independently validated ATAB v0 modules. Lower constants to iconst I32, additions to iadd, and return to return_. Emit an object with cranelift-object and a single atto_entry symbol. No execution loop or JIT. Test wrapping arithmetic and reject unsupported instructions before codegen. Native execution, object emission and isolation are NOT_IMPLEMENTED.
