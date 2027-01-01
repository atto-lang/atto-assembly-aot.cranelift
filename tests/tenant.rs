use atto_assembly_cranelift::compile_tenant_module;
use std::process::Command;

const PEEK: &[u8] = b"ATAB\x03\x01\0\0\x01\0\x01\0\0\0\0\x30\x30\xff";

#[test]
fn admits_only_validated_programs() {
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
        line.contains("movzbl") || line.split([' ', '\t', ',']).any(|t| t == "#0xff" || t == "$0xff")
    }).count();
    assert_eq!(masks, 2, "{text}");
}

/// 4 KiB of memory. Spawns kind 0 into a slot read from memory until it succeeds, then follows a pointer.
/// Offsets start from a local, because a constant offset may be masked with a folded constant.
const V4: &[u8] = b"ATAB\x04\x0c\x01\0\x01\x01\x01\x01\
\x27\x20\0\x30\x40\0\x28\x25\
\x20\0\x30\x30\xff";

#[test]
fn v4_needs_a_tenant_vm_and_known_kinds() {
    assert!(compile_tenant_module(&[V4, PEEK]).is_ok());
    assert!(atto_assembly_cranelift::compile(V4).is_err());
    let mut unknown = V4.to_vec();
    unknown[17] = 2;
    assert_eq!(compile_tenant_module(&[&unknown, PEEK]).unwrap_err(), "spawn of an unknown kind");
    for end in 0..V4.len() { assert!(compile_tenant_module(&[&V4[..end]]).is_err()); }
}

#[test]
fn v4_masks_addresses_and_actor_slots() {
    let path = std::env::temp_dir().join(format!("atto-tenant4-{}.o", std::process::id()));
    std::fs::write(&path, compile_tenant_module(&[V4]).unwrap()).unwrap();
    let dump = Command::new("objdump").arg("-d").arg(&path).output();
    std::fs::remove_file(&path).unwrap();
    let text = String::from_utf8(dump.unwrap().stdout).unwrap();
    let count = |mask: &str| text.lines().filter(|line| line.contains("and")
        && line.split([' ', '\t', ',']).any(|t| t == format!("#{mask}") || t == format!("${mask}"))).count();
    assert_eq!((count("0xfff"), count("0xf")), (3, 1), "{text}");
}

/// 4 KiB of memory, overlapping turns. Every atomic form, at an offset taken from the input.
const V5: &[u8] = b"ATAB\x05\x0c\x00\x01\0\x01\x01\x01\0\
\x43\x43\x51\
\x43\x50\x43\x43\x52\x00\x02\x43\x43\x43\x53\x02\xff";

#[test]
fn v5_needs_a_tenant_vm() {
    assert!(compile_tenant_module(&[V5, V4, PEEK]).is_ok());
    assert!(atto_assembly_cranelift::compile(V5).is_err());
    for end in 0..V5.len() { assert!(compile_tenant_module(&[&V5[..end]]).is_err()); }
}

#[test]
fn v5_atomics_use_an_aligned_mask() {
    let path = std::env::temp_dir().join(format!("atto-tenant5-{}.o", std::process::id()));
    std::fs::write(&path, compile_tenant_module(&[V5]).unwrap()).unwrap();
    let dump = Command::new("objdump").arg("-d").arg(&path).output();
    std::fs::remove_file(&path).unwrap();
    let text = String::from_utf8(dump.unwrap().stdout).unwrap();
    // Store, load, add and compare-exchange. The masks may share one register, never zero.
    let masks = text.lines().filter(|line| line.contains("and")
        && line.split([' ', '\t', ',']).any(|t| t == "#0xffc" || t == "$0xffc")).count();
    assert!((1..=4).contains(&masks), "{masks}\n{text}");
}

/// 1 + f(1), and an actor that keeps its own reference.
const V6: &[u8] = b"ATAB\x06\x08\x00\x02\
\x01\0\x01\x01\0\x20\0\xff\
\0\0\x01\x01\x01\x03\0\0\0\x44\x01\x01\0\0\0\x01\x01\0\0\0\x22\0\x02\xff";

#[test]
fn v6_needs_a_tenant_vm() {
    assert!(compile_tenant_module(&[V6, V5, V4, PEEK]).is_ok());
    assert!(atto_assembly_cranelift::compile(V6).is_err());
    for end in 0..V6.len() { assert!(compile_tenant_module(&[&V6[..end]]).is_err()); }
}

/// 4 KiB of memory, of which 16 bytes are kept, and messages of eight bytes. Writes and reads eight bytes at
/// offsets taken from the message, and sends the sum to the actor in slot 3.
const V7: &[u8] = b"ATAB\x07\x0c\x01\x02\x10\0\x01\0\x01\x02\x02\x01\
\x43\x73\x43\x75\
\x43\x73\x74\x43\x61\x21\0\
\x01\x03\0\0\0\x20\0\x41\x72\xff";

#[test]
fn v7_needs_a_tenant_vm() {
    assert!(compile_tenant_module(&[V7, V6, V5, V4, PEEK]).is_ok());
    assert!(atto_assembly_cranelift::compile(V7).is_err());
    for end in 0..V7.len() { assert!(compile_tenant_module(&[&V7[..end]]).is_err()); }
}

#[test]
fn v7_masks_accesses_of_eight_bytes() {
    let path = std::env::temp_dir().join(format!("atto-tenant7-{}.o", std::process::id()));
    std::fs::write(&path, compile_tenant_module(&[V7]).unwrap()).unwrap();
    let dump = Command::new("objdump").arg("-d").arg(&path).output();
    std::fs::remove_file(&path).unwrap();
    let text = String::from_utf8(dump.unwrap().stdout).unwrap();
    // A store and a load. Their offsets are the same, so they may share one.
    let masks = text.lines().filter(|line| line.contains("and")
        && line.split([' ', '\t', ',']).any(|t| t == "#0xfff" || t == "$0xfff")).count();
    assert!((1..=2).contains(&masks), "{masks}\n{text}");
}

#[test]
fn v7_imports_nothing() {
    let path = std::env::temp_dir().join(format!("atto-tenant7-imports-{}.o", std::process::id()));
    std::fs::write(&path, compile_tenant_module(&[V7]).unwrap()).unwrap();
    let names = Command::new("nm").arg("-u").arg(&path).output();
    std::fs::remove_file(&path).unwrap();
    let names = names.unwrap();
    assert!(names.status.success() && names.stdout.is_empty(), "{}", String::from_utf8_lossy(&names.stdout));
}
