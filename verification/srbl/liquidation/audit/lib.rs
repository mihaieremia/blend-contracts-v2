#![no_std]

// Match the SDK spelling used in the imported Rust. The map macro supplies only
// the empty-map form needed by auction.rs, through the SDK shim's Map::new.
extern crate self as soroban_sdk;
pub use sdk_shim::*;

#[macro_export]
macro_rules! map {
    ($env:expr) => {
        $crate::Map::new($env)
    };
}

extern crate self as soroban_fixed_point_math;

pub trait SorobanFixedPoint {
    fn fixed_mul_ceil(&self, env: &Env, rhs: &Self, scalar: &Self) -> Self;
    fn fixed_mul_floor(&self, env: &Env, rhs: &Self, scalar: &Self) -> Self;
}

impl SorobanFixedPoint for i128 {
    fn fixed_mul_ceil(&self, _: &Env, _: &Self, _: &Self) -> Self {
        unimplemented!("fixed-point correspondence outside the guard proof")
    }

    fn fixed_mul_floor(&self, _: &Env, _: &Self, _: &Self) -> Self {
        unimplemented!("fixed-point correspondence outside the guard proof")
    }
}

#[path = "../../../../pool/src/constants.rs"]
pub mod constants;
#[path = "../../../../pool/src/errors.rs"]
pub mod errors;
#[path = "../../../../pool/src/auctions/auction.rs"]
pub mod auction;

use auction::AuctionData;

// These ports allow the full source module to compile. They have no behavior
// in the audit crate. Only properties independent of these ports are checked.
pub use audit_pool as pool;

pub mod audit_pool {
    use crate::Address;
    pub struct Pool;
    pub struct User {
        pub address: Address,
    }
}

pub mod storage {
    use super::*;
    pub fn has_auction(_: &Env, _: &u32, _: &Address) -> bool {
        unimplemented!("storage correspondence outside the guard proof")
    }

    pub fn get_auction(_: &Env, _: &u32, _: &Address) -> AuctionData {
        unimplemented!("storage correspondence outside the guard proof")
    }

    pub fn set_auction(_: &Env, _: &u32, _: &Address, _: &AuctionData) {
        unimplemented!("storage correspondence outside the guard proof")
    }

    pub fn del_auction(_: &Env, _: &u32, _: &Address) {
        unimplemented!("storage correspondence outside the guard proof")
    }
}

mod user_liquidation_auction {
    use super::*;
    pub fn create_user_liq_auction_data(
        _: &Env, _: &Address, _: &Vec<Address>, _: &Vec<Address>, _: u32,
    ) -> AuctionData {
        unimplemented!("liquidation quote construction outside the guard proof")
    }

    pub fn fill_user_liq_auction(
        _: &Env, _: &mut pool::Pool, _: &AuctionData, _: &Address, _: &mut pool::User, _: bool,
    ) {
        unimplemented!("liquidation position transfer outside the guard proof")
    }
}

mod bad_debt_auction {
    use super::*;
    pub fn create_bad_debt_auction_data(
        _: &Env, _: &Address, _: &Vec<Address>, _: &Vec<Address>, _: u32,
    ) -> AuctionData {
        unimplemented!("bad debt quote construction outside the guard proof")
    }

    pub fn fill_bad_debt_auction(
        _: &Env, _: &mut pool::Pool, _: &AuctionData, _: &mut pool::User, _: bool,
    ) {
        unimplemented!("bad debt position transfer outside the guard proof")
    }
}

mod backstop_interest_auction {
    use super::*;
    pub fn create_interest_auction_data(
        _: &Env, _: &Address, _: &Vec<Address>, _: &Vec<Address>, _: u32,
    ) -> AuctionData {
        unimplemented!("interest quote construction outside the guard proof")
    }

    pub fn fill_interest_auction(_: &Env, _: &mut pool::Pool, _: &AuctionData, _: &Address) {
        unimplemented!("interest position transfer outside the guard proof")
    }
}
