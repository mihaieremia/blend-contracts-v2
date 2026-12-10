#![no_std]

// Marker types for the one-ledger Lean bindings. No runtime host is implemented here.
pub struct Env { _opaque: u64 }
pub struct Request { _opaque: u64 }
pub struct Plan { _opaque: u64 }
pub struct Positions { _opaque: u64 }
use soroban_sdk::{Address, Vec};

pub fn extend_instance(_env: &mut Env) {
    unimplemented!("SDK port")
}

pub fn require_auth(_env: &mut Env, _address: &Address) {
    unimplemented!("SDK port")
}

pub fn current_contract_address(_env: &Env) -> Address {
    unimplemented!("SDK port")
}

pub fn prepare(_env: &mut Env, _owner: &Address, _requests: Vec<Request>) -> Plan {
    unimplemented!("source-linked request preparation")
}

pub fn validate(_env: &Env, _owner: &Address, _plan: &Plan) {
    unimplemented!("modeled request validation")
}

pub fn settle_direct(_env: &mut Env, _plan: &Plan, _spender: &Address, _receiver: &Address) {
    unimplemented!("source-linked direct token settlement")
}

pub fn settle_allowance(_env: &mut Env, _plan: &Plan, _spender: &Address, _receiver: &Address) {
    unimplemented!("source-linked allowance token settlement")
}

pub fn commit_reserve(_env: &mut Env, _plan: &Plan) {
    unimplemented!("SDK port")
}

pub fn commit_positions(_env: &mut Env, _owner: &Address, _plan: &Plan) {
    unimplemented!("SDK port")
}

pub fn positions(_plan: &Plan) -> Positions {
    unimplemented!("prepared position readback")
}
