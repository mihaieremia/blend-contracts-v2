# Blend V2 liquidation settlement

Production revision `0bf9b74d22affa230554c0422d29936011c61e75`. The audit imports the original `User` and validator modules. `prepare.py` copies the unchanged `fill_user_liq_auction` body from the local production source. There are no changes to deployed code.

## Formal coverage

The proof follows the extracted settlement after the auction has been scaled. The partial-fill helper loads the borrower, removes the quoted lot and bid, adds both to the filler, then writes the resulting borrower positions. For a singleton bid and lot on one selected cached reserve, the proof connects all four successful extracted operations to the helper's result. It checks the exact decrease and increase in borrower and filler collateral and debt shares and conservation of the reserve's `b_supply` and `d_supply`.

The model requires positive amounts, successful checked arithmetic and share operations, and projected storage and emissions behavior. The modeled write checks the borrower address and output position maps. Theorem scope ends at this write boundary. Production cache loading, persistent reserve writes, auction scaling and remainder persistence, underlying asset transfers and repayments, whole-transaction rollback and the full-fill bad-debt branch still need production correspondence proofs.

## Wasm coverage

`test_partial_liquidation_persists_conserved_shares_wasm` calls the compiled pool's `submit` for one 25% user-liquidation fill. A fresh public read observes the exact paired changes in collateral and liabilities. All three touched reserves retain both supply totals. The stored auction retains its original start block and exact residual bid and lot. A separate complete liquidation scenario checks that completed auctions are gone and that residual bad debt reaches the backstop. These are execution observations.

## Reproduce

Use the pinned transitive dependencies and Charon/Aeneas release from `srbl doctor` with `soroban-lean` revision `811e606` beside the Blend checkout.

```bash
python3 verification/srbl/liquidation-settlement/prepare.py
srbl extract --manifest srbl.liquidation-settlement.json --out .srbl/settlement-fresh
for file in Funs.lean Types.lean; do
  sed -E "s#(Source: ')[^']*/aeneas-bridge/#\\1<aeneas-bridge>/#" \
    ".srbl/settlement-fresh/BlendSettlement/$file" | \
    diff -u "verification/srbl/liquidation-settlement/lean/BlendSettlement/$file" -
done
srbl statements --manifest srbl.liquidation-settlement.json --out .srbl/settlement-review
cmp verification/srbl/liquidation-settlement/theorems.lock.json .srbl/settlement-review/theorems.lock.json

RUSTUP_TOOLCHAIN=1.81.0 make
RUSTUP_TOOLCHAIN=1.81.0 cargo test --locked -p test-suites --test test_liquidation
```

The live Codex run filled the final reserve-conservation arithmetic step with `omega`. Lean audited the returned candidate.
