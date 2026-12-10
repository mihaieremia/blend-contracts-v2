# Blend V2 amount guard

This trial uses Blend V2 revision `0bf9b74d22affa230554c0422d29936011c61e75` with Soroban Lean `811e606`. The audit crate imports `pool/src/validator.rs` and `pool/src/errors.rs` from the checkout. The `submit` and `submit_with_allowance` source paths both reach this helper through `build_actions_from_request`.

Lean checks that the extracted helper succeeds exactly for nonnegative `i128` amounts and fails for every negative amount. The bindings interpret Rust's `i128::is_negative` as a signed comparison. The extraction models the SDK panic as an assertion failure. The separate Wasm regression checks contract error `8` through both public submission methods.

With pinned `AENEAS_HOME` and the `soroban-lean` checkout next to this fork, run from the fork root.

```bash
srbl extract --manifest srbl.amount.json --out .srbl/reextract
for file in Funs.lean Types.lean; do
  diff -u "verification/srbl/amount/lean/BlendAmount/$file" ".srbl/reextract/BlendAmount/$file"
done
srbl statements --manifest srbl.amount.json --out .srbl/review
cmp verification/srbl/amount/theorems.lock.json .srbl/review/theorems.lock.json
```

Run `make` to prepare the upstream Wasm artifacts, then `cargo test --locked -p test-suites --test test_srbl_amount_guard` to exercise the two public calls locally.

## What the first run needed

- The pool's additional Cargo dependencies require a custom audit crate. The factory scaffold starts without one, then extraction reports unsupported SDK calls including `deploy_v2` and optimized storage unwraps.
- Codex drafted the guard specification. Its first proof session exhausted the allowed tactics before handling the Aeneas bind. After a hand-written normalization step, Codex supplied `omega` to finish the signed arithmetic goal.
- The source-linked proof and Wasm regression run independently. `srbl verify` passed the 334 native pool tests and rebuilt the pool Wasm. It stopped before the regression because the command expects a `wasm-regression` feature in the pool package, and Blend keeps its integration tests in `test-suites`. The full pool still needs extraction models for its host calls.

[Coverage across the Blend audit](coverage.md)
