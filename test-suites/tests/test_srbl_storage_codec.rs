use pool::{PoolDataKey, Request, RequestType};
use soroban_sdk::{
    testutils::Address as _,
    vec,
    xdr::{Int128Parts, ScMapEntry, ScVal},
    Address, Env, IntoVal, Symbol, TryFromVal, Val,
};
use test_suites::{create_fixture_with_data, test_fixture::TokenIndex};

fn raw_value(env: &Env, val: Val) -> ScVal {
    ScVal::try_from_val(env, &val).unwrap()
}

fn projected_signed(value: i128) -> ScVal {
    ScVal::I128(Int128Parts {
        hi: (value >> 64) as i64,
        lo: value as u64,
    })
}

fn fields(value: &ScVal) -> &[ScMapEntry] {
    match value {
        ScVal::Map(Some(entries)) => entries.0.as_slice(),
        _ => panic!("expected a contracttype symbol map"),
    }
}

fn assert_fields(entries: &[ScMapEntry], names: &[&str]) {
    assert_eq!(entries.len(), names.len());
    for (entry, name) in entries.iter().zip(names.iter()) {
        match &entry.key {
            ScVal::Symbol(symbol) => assert_eq!(symbol.0.as_slice(), name.as_bytes()),
            _ => panic!("expected a field symbol"),
        }
    }
}

fn check_pool_storage_schema(wasm: bool) {
    let fixture = create_fixture_with_data(wasm);
    let account = Address::generate(&fixture.env);
    let pool_fixture = &fixture.pools[0];
    let pool = &pool_fixture.pool;
    let token = &fixture.tokens[TokenIndex::WETH];
    let unit = 10i128.pow(token.decimals());
    let index = pool_fixture.reserves[&TokenIndex::WETH];
    token.mint(&account, &(2 * unit));

    let requests = vec![
        &fixture.env,
        Request {
            request_type: RequestType::Supply as u32,
            address: token.address.clone(),
            amount: unit,
        },
    ];
    let positions = pool.submit(&account, &account, &account, &requests);
    let reserve = pool.get_reserve(&token.address).data;
    let positions_key = PoolDataKey::Positions(account.clone());
    let reserve_key = PoolDataKey::ResData(token.address.clone());
    let positions_tag = (Symbol::new(&fixture.env, "Positions"), account);
    let reserve_tag = (Symbol::new(&fixture.env, "ResData"), token.address.clone());
    assert_eq!(
        raw_value(&fixture.env, positions_key.clone().into_val(&fixture.env)),
        raw_value(&fixture.env, positions_tag.into_val(&fixture.env)),
    );
    assert_eq!(
        raw_value(&fixture.env, reserve_key.clone().into_val(&fixture.env)),
        raw_value(&fixture.env, reserve_tag.into_val(&fixture.env)),
    );

    let (raw_positions, raw_reserve) = fixture.env.as_contract(&pool.address, || {
        let storage = fixture.env.storage().persistent();
        let positions: Val = storage.get(&positions_key).unwrap();
        let reserve: Val = storage.get(&reserve_key).unwrap();
        (
            raw_value(&fixture.env, positions),
            raw_value(&fixture.env, reserve),
        )
    });
    let position_entries = fields(&raw_positions);
    assert_fields(position_entries, &["collateral", "liabilities", "supply"]);
    assert!(fields(&position_entries[0].val).is_empty());
    assert!(fields(&position_entries[1].val).is_empty());
    let supply = fields(&position_entries[2].val);
    assert_eq!(supply.len(), 1);
    assert_eq!(supply[0].key, ScVal::U32(index));
    assert_eq!(
        supply[0].val,
        projected_signed(positions.supply.get(index).unwrap()),
    );

    let reserve_entries = fields(&raw_reserve);
    assert_fields(
        reserve_entries,
        &[
            "b_rate",
            "b_supply",
            "backstop_credit",
            "d_rate",
            "d_supply",
            "ir_mod",
            "last_time",
        ],
    );
    let projected_reserve_values = [
        projected_signed(reserve.b_rate),
        projected_signed(reserve.b_supply),
        projected_signed(reserve.backstop_credit),
        projected_signed(reserve.d_rate),
        projected_signed(reserve.d_supply),
        projected_signed(reserve.ir_mod),
        ScVal::U64(reserve.last_time),
    ];
    for (entry, projected) in reserve_entries.iter().zip(projected_reserve_values) {
        assert_eq!(entry.val, projected);
    }
}

#[test]
fn native_pool_submission_preserves_expected_storage_schema() {
    check_pool_storage_schema(false);
}

#[test]
fn wasm_pool_submission_preserves_expected_storage_schema() {
    check_pool_storage_schema(true);
}
