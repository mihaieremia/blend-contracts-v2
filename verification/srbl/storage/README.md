# Blend V2 pool submission commits

The audit source slicer selects both public submission bodies from `contract.rs` and follows them to `execute_submit`, `User::load`, `User::store`, `Pool::store_cached_reserves`, and `Reserve::store`. It selects the corresponding position and reserve readers and writers from `storage.rs`. Charon and Aeneas translate that slice to Lean.

For a successful submission in the projection, Lean checks that the cache loop writes each marked reserve in order and that the user write commits the exact prepared position. When reserve cache keys agree with the stored reserve assets, the next user load and raw reserve read see those committed values. A proof composes two such submissions and checks both readbacks in order. Other reserve values are preserved. The proof also shows that a prepared submission can succeed with valid addresses and a complete cache.

## What the proof assumes

The audit translates the immutable SDK environment handle into an explicit mutable environment so writes appear in the generated state transition. The audit environment models addresses by distinct `u32` values and stores native typed positions and reserve data in two lists, keeping the production distinction between position and reserve-data keys. It does not formalize Soroban's host serialization, storage permissions, lifetime, or rollback.

The source-level request generation, validation, authentication, and token transfers are boundaries. Both wrappers retain their production control flow, and the model supplies the positions, cached reserves and write list that would result from successful action processing. TTL operations preserve the values in scope. The native and Wasm tests exercise concrete requests against unmodified contract code, including repeated supply and repayment across separate calls and both transfer modes. The Wasm test compares reserve totals and stored user positions after each actual invocation.

The reserve theorem is about `storage::get_res_data`. The real public `get_reserve` can apply interest after loading that data.

## Reproduce

Use the pinned Charon and Aeneas bundle in `AENEAS_HOME` and put Soroban Lean at revision `811e606` beside the Blend checkout. From the Blend root, run these checks with Rust `1.81.0`.

```bash
export RUSTUP_TOOLCHAIN=1.81.0
make
python3 verification/srbl/storage/source_slice.py
git diff --exit-code -- verification/srbl/storage/audit/source_slice.rs
srbl extract --manifest srbl.storage.json --out .srbl/storage-extract
for file in Funs.lean Types.lean; do
  cmp ".srbl/storage-extract/BlendStorage/$file" "verification/srbl/storage/lean/BlendStorage/$file"
done
srbl statements --manifest srbl.storage.json --out .srbl/storage-review
cmp verification/srbl/storage/theorems.lock.json .srbl/storage-review/theorems.lock.json
cargo test --locked -p test-suites --test test_srbl_share_accounting
```
