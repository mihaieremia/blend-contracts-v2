// Automatically copied by prepare.py. Do not edit.
// Source: pool/src/auctions/user_liquidation_auction.rs:206
pub fn fill_user_liq_auction(
    e: &Env,
    pool: &mut Pool,
    auction_data: &AuctionData,
    user: &Address,
    filler_state: &mut User,
    is_full_fill: bool,
) {
    let mut user_state = User::load(e, user);
    user_state.rm_positions(e, pool, auction_data.lot.clone(), auction_data.bid.clone());
    filler_state.add_positions(e, pool, auction_data.lot.clone(), auction_data.bid.clone());

    if is_full_fill {
        check_and_handle_user_bad_debt(e, pool, user, &mut user_state);
    }
    user_state.store(e);
}
