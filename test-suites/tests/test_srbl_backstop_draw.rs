use soroban_sdk::Error;
use test_suites::{create_fixture_with_data, test_fixture::SCALAR_7};

#[test]
fn wasm_draws_commit_pool_debits_and_matching_lp_transfers() {
    let fixture = create_fixture_with_data(true);
    let backstop = &fixture.backstop;
    let pool = &fixture.pools[0].pool.address;
    let recipient = &fixture.users[0];
    let start = backstop.pool_data(pool);
    let start_vault = fixture.lp.balance(&backstop.address);
    let start_recipient = fixture.lp.balance(recipient);
    let mut drawn = 0;

    for amount in [250 * SCALAR_7, 400 * SCALAR_7] {
        backstop.draw(pool, &amount, recipient);
        drawn += amount;
        let committed = backstop.pool_data(pool);
        assert_eq!(committed.tokens, start.tokens - drawn);
        assert_eq!(committed.shares, start.shares);
        assert_eq!(committed.q4w_pct, start.q4w_pct);
        assert_eq!(fixture.lp.balance(&backstop.address), start_vault - drawn);
        assert_eq!(fixture.lp.balance(recipient), start_recipient + drawn);
    }

    let committed = backstop.pool_data(pool);
    let excessive = committed.tokens + 1;
    assert_eq!(
        backstop.try_draw(pool, &excessive, recipient),
        Err(Ok(Error::from_contract_error(1003)))
    );
    assert_eq!(backstop.pool_data(pool).tokens, committed.tokens);
    assert_eq!(fixture.lp.balance(&backstop.address), start_vault - drawn);
    assert_eq!(fixture.lp.balance(recipient), start_recipient + drawn);
}
