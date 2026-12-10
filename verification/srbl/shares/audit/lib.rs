#![no_std]

use soroban_fixed_point_math::SorobanFixedPoint;
use soroban_sdk::{Address, Env};

include!(concat!(env!("OUT_DIR"), "/reserve_conversions.rs"));
