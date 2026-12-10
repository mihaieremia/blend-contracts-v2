#![no_std]

use soroban_sdk::{Address, Env, Map};

pub type Shares = Map<u32, i128>;

pub fn load_positions(_: &Env, _: &Address) -> (Shares, Shares, Shares) {
    unimplemented!("position-load boundary")
}

pub fn store_positions(_: &Env, _: &Address, _: &Shares, _: &Shares, _: &Shares) {
    unimplemented!("position-store boundary")
}
