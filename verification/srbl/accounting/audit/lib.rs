#![no_std]

extern crate self as soroban_fixed_point_math;

use soroban_sdk::{Address, Env};

#[path = "../../../../pool/src/constants.rs"]
mod constants;
#[path = "../../../../pool/src/errors.rs"]
pub mod errors;
#[path = "../../../../pool/src/validator.rs"]
pub mod validator;
pub use errors::PoolError;

// Only the six in-memory share mutations are checked. The other functions in
// user.rs must still typecheck against the surrounding audit projection.
pub trait SorobanFixedPoint {
    fn fixed_div_ceil(&self, env: &Env, divisor: &i128, scalar: &i128) -> i128;
}

impl SorobanFixedPoint for i128 {
    fn fixed_div_ceil(&self, _: &Env, _: &i128, _: &i128) -> i128 {
        unimplemented!("bad-debt conversion outside this slice")
    }
}

pub mod emissions {
    use super::{Address, Env};

    // Condition of the projection: the emissions call returns successfully.
    // Its ledger effects are outside the in-memory share accounting theorem.
    pub fn update_emissions(_: &Env, _: u32, _: i128, _: i128, _: &Address, _: i128) {}
}

pub mod storage {
    use super::{pool_model::user::Positions, Address, Env};

    pub fn get_user_positions(_: &Env, _: &Address) -> Positions {
        unimplemented!("loading persistent positions outside this slice")
    }

    pub fn set_user_positions(_: &Env, _: &Address, _: &Positions) {
        unimplemented!("committing persistent positions outside this slice")
    }
}

#[path = "pool/mod.rs"]
pub mod pool_model;
