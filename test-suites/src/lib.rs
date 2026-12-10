#![allow(clippy::all)]
pub mod backstop;
pub mod emitter;
pub mod liquidity_pool;
pub mod oracle;
pub mod pool;
pub mod pool_factory;
mod setup;
pub use setup::create_fixture_with_data;
pub mod assertions;
pub mod moderc3156;
pub mod snapshot;
pub mod test_fixture;
pub mod token;

fn wasm_for_test(variable: &str, bundled: &'static [u8]) -> std::borrow::Cow<'static, [u8]> {
    match std::env::var_os(variable) {
        Some(path) => std::fs::read(path)
            .unwrap_or_else(|error| panic!("cannot load {variable}: {error}"))
            .into(),
        None => bundled.into(),
    }
}
