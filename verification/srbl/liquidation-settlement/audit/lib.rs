#![no_std]

extern crate self as soroban_fixed_point_math;

use soroban_sdk::{Address, Env, Map};

#[path = "../../../../pool/src/constants.rs"]
mod constants;
#[path = "../../../../pool/src/errors.rs"]
pub mod errors;
#[path = "../../../../pool/src/validator.rs"]
pub mod validator;
pub use errors::PoolError;

pub trait SorobanFixedPoint {
    fn fixed_div_ceil(&self, env: &Env, divisor: &i128, scalar: &i128) -> i128;
}

impl SorobanFixedPoint for i128 {
    fn fixed_div_ceil(&self, _: &Env, _: &i128, _: &i128) -> i128 {
        unimplemented!("bad-debt conversion outside the projection")
    }
}

#[path = "pool/mod.rs"]
pub mod pool_model;

pub mod emissions {
    use super::{Address, Env};

    // The projected emissions call succeeds without changing modeled shares.
    pub fn update_emissions(_: &Env, _: u32, _: i128, _: i128, _: &Address, _: i128) {}
}

pub mod storage {
    use super::{pool_model::user::Positions, Address, Env};

    pub fn get_user_positions(env: &Env, address: &Address) -> Positions {
        let (liabilities, collateral, supply) = settlement_ports::load_positions(env, address);
        Positions { liabilities, collateral, supply }
    }

    pub fn set_user_positions(env: &Env, address: &Address, positions: &Positions) {
        settlement_ports::store_positions(
            env,
            address,
            &positions.liabilities,
            &positions.collateral,
            &positions.supply,
        );
    }
}

pub struct AuctionData {
    pub bid: Map<Address, i128>,
    pub lot: Map<Address, i128>,
    pub block: u32,
}

pub mod liquidate {
    use super::{
        pool_model::{user::User, Pool},
        Address, AuctionData, Env,
    };

    fn check_and_handle_user_bad_debt(_: &Env, _: &mut Pool, _: &Address, _: &mut User) -> bool {
        unimplemented!("this projection covers partial fills")
    }

    include!("production_fill.rs");
}
