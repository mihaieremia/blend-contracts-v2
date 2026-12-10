# Blend reserve share conversions

Verified against the Blend V2 source at `0bf9b74`. The audit crate reads the six nominal conversion methods from `pool/src/pool/reserve.rs` on each build. It also reads the reserve types and the fixed-point scale from the source checkout. The build script keeps each selected method's signature and body and omits the unrelated methods and SDK serializers. The generated Lean calls preserve the two rate fields, the scale, the operand order, and the rounding direction.

The proof checks ten properties:

- bToken to asset uses floor. dToken to asset uses ceiling.
- Asset to bToken and asset to dToken each have exact floor and ceiling theorems for the respective down and up methods, with positive rates.
- For either token, successful up and down quotes differ by at most one share unit, and up is at least down.
- At an unchanged positive rate, a successful floor/floor supply quote round trip returns at most the initial assets. A successful ceil/ceil debt quote round trip returns at least the initial asset-denominated obligation.

In this extraction, `soroban-fixed-point-math` 1.3.0 is an opaque dependency. The four calls are bound to the existing checked i128/i256 rounding models in `SorobanLeanAeneas.Rounding`, with no new axioms. The contract between these models and the actual dependency and Soroban host remains an assumption. The theorems describe successful helper calls. Public endpoint execution, reserve storage changes, interest accrual, and transfers are outside this proof. Endpoint names in the manifest record the relevant submission routes.

## Reproduce

Use the pinned Aeneas bundle and put the `soroban-lean` checkout beside the Blend checkout, matching the layout of the amount audit. Run from the Blend checkout root with fresh output directories.

```sh
srbl extract --manifest srbl.shares.json --out .srbl/shares-extracted
srbl statements --manifest srbl.shares.json --out .srbl/shares-statements
cmp verification/srbl/shares/theorems.lock.json .srbl/shares-statements/theorems.lock.json
cargo +stable test --locked --manifest-path verification/srbl/shares/audit/Cargo.toml --test conversions
cargo +1.81.0 test --locked -p pool test_to_ --lib
```

Cargo can change the build-output path in generated Lean source comments across machines. The audit lock pins the Rust dependency versions and the statement lock pins the checked Lean signatures. The audit-only lock updates `ethnum` to 1.5.3 for compatibility with the pinned extractor's compiler. Blend's production lockfile retains its original version.

The audit-native tests cover opposite rounding directions, a same-rate round trip, and the i256 fallback on an intermediate product that exceeds i128 while the final quotient fits. The Blend unit test command exercises existing production conversion tests. Codex supplied the last tactic for the supply round-trip theorem via `srbl prove --provider codex`. Lean checked the result on its first attempt.
