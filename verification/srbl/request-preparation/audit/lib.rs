#![no_std]

use soroban_sdk::{panic_with_error, Env, Map, Vec};

pub type Address = u32;

#[path = "../../../../pool/src/constants.rs"]
mod constants;
use constants::SCALAR_12;

#[path = "../../../../pool/src/errors.rs"]
pub mod errors;
use errors::PoolError;

#[path = "../../../../pool/src/validator.rs"]
pub mod validator;
use validator::require_nonnegative;

pub struct PoolConfig {
    pub status: u32,
}

#[derive(Clone)]
pub struct ReserveConfig {
    pub index: u32,
    pub supply_cap: i128,
    pub enabled: bool,
}

#[derive(Clone)]
pub struct Reserve {
    pub asset: Address,
    pub config: ReserveConfig,
    pub data: ReserveData,
    pub scalar: i128,
}

pub struct Pool {
    pub config: PoolConfig,
    pub reserves: Map<Address, Reserve>,
    pub reserves_to_store: Vec<Address>,
    pub loaded_reserve: Reserve,
}

struct PoolEvents;
impl PoolEvents {
    fn supply(_: &Env, _: Address, _: Address, _: i128, _: i128) {}
}

pub mod emissions {
    use super::{Address, Env};

    pub fn update_emissions(_: &Env, _: u32, _: i128, _: i128, _: &Address, _: i128) {}
}

trait SorobanFixedPoint {
    fn fixed_div_floor(&self, env: &Env, denominator: &Self, scalar: &Self) -> Self;
    fn fixed_mul_floor(&self, env: &Env, multiplier: &Self, scalar: &Self) -> Self;
}

impl SorobanFixedPoint for i128 {
    fn fixed_div_floor(&self, _: &Env, denominator: &Self, scalar: &Self) -> Self {
        preparation_ports::fixed_div_floor(*self, *scalar, *denominator)
    }

    fn fixed_mul_floor(&self, _: &Env, multiplier: &Self, scalar: &Self) -> Self {
        preparation_ports::fixed_mul_floor(*self, *multiplier, *scalar)
    }
}

include!("source_slice.rs");
