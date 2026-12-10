# Backstop balance updates

The audit crate copies `PoolBalance` and the four local update methods verbatim from `backstop/src/backstop/pool.rs`. The runner imports the published error enum directly. It models the shim's panic path and uses Aeneas checked arithmetic for `i128`.

Lean checks the exact deltas for deposits, withdrawals, queueing, and dequeueing. It checks that a successful withdrawal requires sufficient tokens, total shares, and queued shares, and leaves the number of unqueued shares unchanged. An equal successful deposit, queue, and withdrawal restores the three local balances. Codex supplied the arithmetic tactic for unqueued share conservation.

The local methods are used by `deposit`, `donate`, `withdraw`, `draw`, `queue_withdrawal`, and `dequeue_withdrawal`. The proof is about the in-memory balance passed to those helpers. Pricing, token transfers, persistent writes, authorization, and transaction commit are separate claims.

From the fork root with pinned `srbl` and extraction tools:

```bash
python3 verification/srbl/backstop-balance/source_slice.py
srbl extract --manifest srbl.backstop-balance.json --out .srbl/backstop-reextract
for file in Funs.lean Types.lean; do
  diff -u "verification/srbl/backstop-balance/lean/BackstopBalance/$file" ".srbl/backstop-reextract/BackstopBalance/$file"
done
srbl statements --manifest srbl.backstop-balance.json --out .srbl/backstop-review
cmp verification/srbl/backstop-balance/theorems.lock.json .srbl/backstop-review/theorems.lock.json
```

The 71 upstream native tests for the backstop module passed. The added Wasm test deploys the backstop and pool from the built artifacts, runs two deposit, queue, dequeue, requeue, and withdrawal cycles, and checks committed pool totals and LP token balances after each cycle. Run it with `cargo test --locked -p test-suites --test test_srbl_backstop_balance` after `make`.
