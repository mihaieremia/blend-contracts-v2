use soroban_sdk::{Address, Env};

#[path = "../../../../../pool/src/pool/user.rs"]
pub mod user;

pub struct ReserveConfig {
    pub index: u32,
}

pub struct ReserveData {
    pub b_rate: i128,
    pub b_supply: i128,
    pub d_supply: i128,
}

pub struct Reserve {
    pub config: ReserveConfig,
    pub data: ReserveData,
    pub scalar: i128,
}

impl Reserve {
    pub fn to_asset_from_d_token(&self, _: &Env, _: i128) -> i128 {
        unimplemented!("underlying conversion outside this slice")
    }
}

pub struct Pool;

impl Pool {
    pub fn load_reserve(&mut self, _: &Env, _: &Address, _: bool) -> Reserve {
        unimplemented!("reserve loading outside this slice")
    }

    pub fn cache_reserve(&mut self, _: Reserve) {
        unimplemented!("reserve caching outside this slice")
    }
}
