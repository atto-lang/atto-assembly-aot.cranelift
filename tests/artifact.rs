use atto_assembly_cranelift::{compile_tenant_module, tenant_artifact_key, ARTIFACT_MARK};

const ZERO: &[u8] = b"ATAB\x05\x08\x00\x01\0\0\x01\0\x01\0\0\0\0\xff";
const INPUT: &[u8] = b"ATAB\x05\x08\x00\x01\0\0\x01\0\x43\xff";

/// The one key in an object. More or fewer than one is an error.
fn key_in(object: &[u8]) -> [u8; 32] {
    let at: Vec<usize> = object.windows(16).enumerate().filter(|(_, w)| w == ARTIFACT_MARK).map(|(i, _)| i).collect();
    assert_eq!(at.len(), 1);
    object[at[0] + 16..at[0] + 48].try_into().unwrap()
}

#[test]
fn a_module_carries_the_key_of_its_programs() {
    for programs in [&[ZERO][..], &[INPUT], &[ZERO, INPUT], &[INPUT, ZERO]] {
        let key = tenant_artifact_key(programs).unwrap();
        assert_eq!(key_in(&compile_tenant_module(programs).unwrap()), key);
    }
}

#[test]
fn every_program_byte_and_position_changes_the_key() {
    let key = |programs: &[&[u8]]| tenant_artifact_key(programs).unwrap();
    let mut seen = vec![key(&[ZERO]), key(&[ZERO, INPUT]), key(&[INPUT, ZERO]), key(&[ZERO, ZERO]), key(&[&[ZERO, INPUT].concat()])];
    for i in 0..ZERO.len() {
        let mut changed = ZERO.to_vec();
        changed[i] ^= 1;
        seen.push(key(&[&changed]));
    }
    let count = seen.len();
    seen.sort();
    seen.dedup();
    assert_eq!(seen.len(), count);
}
