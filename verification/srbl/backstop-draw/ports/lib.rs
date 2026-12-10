#![no_std]

use soroban_sdk::{Address, Env};

pub fn extend_instance(_env: &mut Env) {
    unimplemented!("SDK port")
}

pub fn require_auth(_env: &mut Env, _account: &Address) {
    unimplemented!("SDK port")
}

pub fn get_balance(_env: &Env, _pool: &Address) -> (i128, i128, i128) {
    unimplemented!("SDK port")
}

pub fn set_balance(_env: &mut Env, _pool: &Address, _balance: (i128, i128, i128)) {
    unimplemented!("SDK port")
}

pub fn get_backstop_token(_env: &Env) -> Address {
    unimplemented!("SDK port")
}

pub fn current_contract_address(_env: &Env) -> Address {
    unimplemented!("SDK port")
}

pub fn transfer(_env: &mut Env, _token: &Address, _from: &Address, _to: &Address, _amount: &i128) {
    unimplemented!("SDK port")
}

pub fn emit_draw(_env: &mut Env, _pool: Address, _to: Address, _amount: i128) {
    unimplemented!("SDK port")
}
