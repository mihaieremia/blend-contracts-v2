# Pool token settlement

The audit projects the production `submit` and `submit_with_allowance` wrappers, `execute_submit`, and the two transfer-loop helpers from Blend V2 `0bf9b74`. The build script threads a typed journal through the original token calls. The journal keeps the token, principal addresses, amount, and whether the operation uses an allowance. In Lean, each journal entry is executed through the existing nested Stellar Asset host model.

Lean checks the exact two gross legs emitted by the projected direct endpoint, that the allowance endpoint selects the source netting helper and schedules exact outgoing minus incoming amounts per token, and that either successful modeled replay conserves each token over a closed set of contract addresses. Failed modeled settlement returns the original ledger state through the existing atomic host wrapper.

The Wasm suite exercises the deployed pool in a local Soroban test environment. It checks gross versus net transfer deltas with distinct owner, spender, and recipient, net incoming and outgoing settlement, and a zero net amount. It also checks that a failed later leg leaves token balances, allowance, reserve supply, and positions as they were before both the direct and allowance batches.

The projection receives prepared actions and outcomes for TTL, validation and storage. It assumes entrypoint authorization has succeeded before preparing the journal. Host replay enforces the modeled SAC authorization and allowance rules. The Lean proof covers contract addresses and the SAC model. Arbitrary custom token implementations, full storage effects, and account and muxed address paths are outside the proof. Runtime tests use the fixture's test authorization.

## Use after request preparation

`buildJournal` runs the extracted transfer route on the prepared action maps. Its inputs are the pool ID, the action batch, the spender and receiver, and the allowance flag. `settlePrepared` takes the caller's common `EnvState`, derives the pool ID from it, and replays the resulting journal through the SAC host model. The projected source wrappers agree with this reusable step under their preparation and validation hypotheses.

Successful settlement preserves the invocation context and each token's balance sum over a duplicate-free list containing the pool, spender, and receiver. Token replay also preserves every non-temporary slot disjoint from recorded SAC balance keys. In particular, if both prepared maps exclude the pool contract as a token ID, the step preserves the pool's non-temporary slots, including its persistent positions and reserves. This frame concerns only the transfer step. A separate commit can then update the pool slots intentionally.

## Reproduce

Place the pinned `soroban-lean` checkout beside the Blend checkout and use the pinned Aeneas bundle. From the Blend checkout, with native Cargo using the upstream-compatible Rust toolchain, run:

```sh
srbl suite --workspace . --manifest srbl.transfers-suite.json --out .srbl/token-suites
```

The regeneration driver normalizes machine-dependent source paths in the generated comments and the matching LLBC inventory entries. It leaves function bodies and source spans intact.
