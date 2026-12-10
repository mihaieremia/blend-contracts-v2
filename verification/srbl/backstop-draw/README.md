# Backstop draw through storage and token transfer

The projection starts at Blend's public `draw` function and follows `execute_draw` through pool balance lookup, checked subtraction, storage write, LP token transfer, and event emission. `source_ports.py` checks the source anchors and makes the SDK calls stateful for Aeneas. It keeps the original balance subtraction, amount guard, call order, and transfer arguments. The source pin is Blend V2 `0bf9b74d22affa230554c0422d29936011c61e75`.

For a successful draw to a distinct recipient, Lean checks the selected pool's readable debit, unchanged share counts and other pool entries, matching LP-token debits and credits, and the appended draw event. It also checks that a transfer shortfall preserves the pre-call state under the modeled transaction commit rule.

The host model uses a typed per-pool balance map and assumes the authorization predicate and storage write permission supplied to it. The model omits TTL and represents Comet LP transfer as an equal debit and credit in the selected token. Transaction atomicity is checked against the model's success-only commit rule. The Wasm regression checks two withdrawals via the compiled `draw` endpoint and an expected overdraw rejection before the transfer, using local test authorizations.

With pinned `srbl` and Aeneas, run `make` for the upstream test fixture artifacts. Then run the suite from the Blend root. The report links the Wasm `draw` export to the projected Rust entrypoint and records the opaque host calls. The fixture uses the three freshly built artifacts supplied by `srbl` at runtime.

```bash
export RUSTUP_TOOLCHAIN=1.81.0
srbl suite --manifest srbl.backstop-draw-suite.json --out .srbl/draw-suite
```
