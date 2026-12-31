use atto_assembly_cranelift::compile_tenant_module;
use std::process::Command;

const PEEK: &[u8] = b"ATAB\x03\x01\0\0\x01\0\x01\0\0\0\0\x30\x30\xff";

#[test]
fn admits_only_validated_v3() {
    assert!(compile_tenant_module(&[PEEK, PEEK]).is_ok());
    assert!(compile_tenant_module(&[]).is_err());
    assert!(compile_tenant_module(&vec![PEEK; 65]).is_err());
    // v0 has no memory profile, and one bad program refuses the whole module
    assert!(compile_tenant_module(&[b"ATAB\0\x01\0\0\0\0\xff"]).is_err());
    for end in 0..PEEK.len() { assert!(compile_tenant_module(&[PEEK, &PEEK[..end]]).is_err()); }
}

#[test]
fn tenant_code_masks_every_guest_access() {
    let path = std::env::temp_dir().join(format!("atto-tenant-{}.o", std::process::id()));
    std::fs::write(&path, compile_tenant_module(&[PEEK]).unwrap()).unwrap();
    let dump = Command::new("objdump").arg("-d").arg(&path).output();
    std::fs::remove_file(&path).unwrap();
    let text = String::from_utf8(dump.unwrap().stdout).unwrap();
    let masks = text.lines().filter(|line| {
        line.contains("movzbl") || line.contains("#0xff") || line.contains("$0xff,")
    }).count();
    assert_eq!(masks, 2, "{text}");
}
