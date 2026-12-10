use soroban_sdk::{panic_with_error, Address, Env};

#[path = "../../../../../pool/src/pool/user.rs"]
pub mod user;

#[derive(Clone)]
pub struct ReserveConfig {
    pub index: u32,
}

#[derive(Clone)]
pub struct ReserveData {
    pub b_rate: i128,
    pub b_supply: i128,
    pub d_supply: i128,
}

#[derive(Clone)]
pub struct Reserve {
    pub asset: Address,
    pub config: ReserveConfig,
    pub data: ReserveData,
    pub scalar: i128,
}

impl Reserve {
    pub fn to_asset_from_d_token(&self, _: &Env, _: i128) -> i128 {
        unimplemented!("underlying conversion outside the projection")
    }
}

pub struct Pool {
    pub reserve: Reserve,
}

impl Pool {
    pub fn load_reserve(&mut self, env: &Env, asset: &Address, _: bool) -> Reserve {
        if self.reserve.asset != *asset {
            panic_with_error!(env, crate::PoolError::InternalReserveNotFound);
        }
        self.reserve.clone()
    }

    pub fn cache_reserve(&mut self, reserve: Reserve) {
        self.reserve = reserve;
    }
}
