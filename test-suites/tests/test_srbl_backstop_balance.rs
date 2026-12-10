use test_suites::{create_fixture_with_data, test_fixture::SCALAR_7};

#[test]
fn wasm_backstop_reconciles_two_deposit_queue_withdraw_cycles() {
    let fixture = create_fixture_with_data(true);
    let user = &fixture.users[0];
    let backstop = &fixture.backstop;
    let pool = &fixture.pools[0].pool.address;
    let initial = backstop.pool_data(pool);
    let user_tokens = fixture.lp.balance(user);
    let backstop_tokens = fixture.lp.balance(&backstop.address);
    assert_eq!(initial.q4w_pct, 0);

    for tokens in [500 * SCALAR_7, 700 * SCALAR_7] {
        let shares = backstop.deposit(user, pool, &tokens);
        assert_eq!(shares, tokens);
        let deposited = backstop.pool_data(pool);
        assert_eq!(deposited.tokens, initial.tokens + tokens);
        assert_eq!(deposited.shares, initial.shares + shares);
        assert_eq!(fixture.lp.balance(user), user_tokens - tokens);
        assert_eq!(
            fixture.lp.balance(&backstop.address),
            backstop_tokens + tokens
        );

        let queued = backstop.queue_withdrawal(user, pool, &shares);
        assert_eq!(queued.amount, shares);
        assert!(backstop.pool_data(pool).q4w_pct > 0);
        backstop.dequeue_withdrawal(user, pool, &shares);
        let dequeued = backstop.pool_data(pool);
        assert_eq!(dequeued.tokens, deposited.tokens);
        assert_eq!(dequeued.shares, deposited.shares);
        assert_eq!(dequeued.q4w_pct, 0);

        backstop.queue_withdrawal(user, pool, &shares);
        fixture.jump(17 * 24 * 60 * 60 + 1);
        assert_eq!(backstop.withdraw(user, pool, &shares), tokens);
        let final_balance = backstop.pool_data(pool);
        assert_eq!(final_balance.tokens, initial.tokens);
        assert_eq!(final_balance.shares, initial.shares);
        assert_eq!(final_balance.q4w_pct, initial.q4w_pct);
        assert_eq!(fixture.lp.balance(user), user_tokens);
        assert_eq!(fixture.lp.balance(&backstop.address), backstop_tokens);
    }
}
