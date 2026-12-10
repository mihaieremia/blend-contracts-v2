import BlendAccounting
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result
open blend_accounting_audit pool_model pool_model.user

namespace BlendAccountingProof

abbrev Env := soroban_sdk_aeneas_shim.Env
abbrev Shares := soroban_sdk_aeneas_shim.Map U32 I128

open soroban_sdk_aeneas_shim (Map)

noncomputable def balance (shares : Shares) (index : U32) : Int :=
  (core.option.Option.unwrap_or (Map.lookup shares index) 0#i128).val

private theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : x >>= f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x using Result.cases
  case ret a => exact ⟨a, rfl, by simpa using h⟩
  case vis => simp at h
  case div => simp at h

private theorem add_ok_val {x y z : I128} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have he := IScalar.add_equiv x y
  rw [h] at he
  exact he.2.1

private theorem sub_ok_val {x y z : I128} (h : x - y = ok z) :
    z.val = x.val - y.val := by
  have he := IScalar.sub_equiv x y
  rw [h] at he
  exact he.2.1

private theorem lookup_erase_self (shares : Shares) (index : U32) :
    Map.lookup (Map.erase shares index) index = none := by
  induction shares with
  | nil => simp [Map.lookup, Map.erase]
  | cons entry tail ih =>
    by_cases h : entry.1 = index <;> simp [Map.lookup, Map.erase, h] at ih ⊢

/-- Exact change to this position and its reserve total, on success. -/
theorem add_supply_delta (user : User) (env : Env) (reserve : Reserve)
    (amount : I128) {afterUser : User} {afterReserve : Reserve}
    (run : User.add_supply user env reserve amount = ok (afterUser, afterReserve)) :
    balance afterUser.positions.supply reserve.config.index =
      balance user.positions.supply reserve.config.index + amount.val ∧
    afterReserve.data.b_supply.val = reserve.data.b_supply.val + amount.val := by
  unfold User.add_supply at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨before, readBefore, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨next, nextOk, run⟩ := bind_ok_inv run
  obtain ⟨entries, mapOk, run⟩ := bind_ok_inv run
  obtain ⟨_, totalOk, run⟩ := bind_ok_inv run
  simp at run
  obtain ⟨rfl, rfl⟩ := run
  have beforeVal : before.val = balance user.positions.supply reserve.config.index := by
    apply congrArg IScalar.val
    simpa [User.get_supply, Map.get, balance] using readBefore.symm
  have nextVal := add_ok_val nextOk
  constructor
  · rw [← beforeVal, ← nextVal]
    simp [Map.set] at mapOk
    rw [← mapOk]
    simp [balance, Map.lookup, core.option.Option.unwrap_or]
  · exact add_ok_val totalOk

/-- Exact change to this position and its reserve total, on success. -/
theorem remove_supply_delta (user : User) (env : Env) (reserve : Reserve)
    (amount : I128) {afterUser : User} {afterReserve : Reserve}
    (run : User.remove_supply user env reserve amount = ok (afterUser, afterReserve)) :
    balance afterUser.positions.supply reserve.config.index =
      balance user.positions.supply reserve.config.index - amount.val ∧
    afterReserve.data.b_supply.val = reserve.data.b_supply.val - amount.val := by
  unfold User.remove_supply at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨before, readBefore, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨next, nextOk, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨entries, mapOk, run⟩ := bind_ok_inv run
  obtain ⟨_, totalOk, run⟩ := bind_ok_inv run
  simp at run
  obtain ⟨rfl, rfl⟩ := run
  have beforeVal : before.val = balance user.positions.supply reserve.config.index := by
    apply congrArg IScalar.val
    simpa [User.get_supply, Map.get, balance] using readBefore.symm
  have nextVal := sub_ok_val nextOk
  constructor
  · rw [← beforeVal, ← nextVal]
    split at mapOk
    · rename_i hZero
      simp [Map.remove] at mapOk
      rw [← mapOk, hZero]
      simp [balance, lookup_erase_self, core.option.Option.unwrap_or]
    · simp [Map.set] at mapOk
      rw [← mapOk]
      simp [balance, Map.lookup, core.option.Option.unwrap_or]
  · exact sub_ok_val totalOk

/-- Exact change to this position and its reserve total, on success. -/
theorem add_collateral_delta (user : User) (env : Env) (reserve : Reserve)
    (amount : I128) {afterUser : User} {afterReserve : Reserve}
    (run : User.add_collateral user env reserve amount = ok (afterUser, afterReserve)) :
    balance afterUser.positions.collateral reserve.config.index =
      balance user.positions.collateral reserve.config.index + amount.val ∧
    afterReserve.data.b_supply.val = reserve.data.b_supply.val + amount.val := by
  unfold User.add_collateral at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨before, readBefore, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨next, nextOk, run⟩ := bind_ok_inv run
  obtain ⟨entries, mapOk, run⟩ := bind_ok_inv run
  obtain ⟨_, totalOk, run⟩ := bind_ok_inv run
  simp at run
  obtain ⟨rfl, rfl⟩ := run
  have beforeVal : before.val = balance user.positions.collateral reserve.config.index := by
    apply congrArg IScalar.val
    simpa [User.get_collateral, Map.get, balance] using readBefore.symm
  have nextVal := add_ok_val nextOk
  constructor
  · rw [← beforeVal, ← nextVal]
    simp [Map.set] at mapOk
    rw [← mapOk]
    simp [balance, Map.lookup, core.option.Option.unwrap_or]
  · exact add_ok_val totalOk

/-- Exact change to this position and its reserve total, on success. -/
theorem remove_collateral_delta (user : User) (env : Env) (reserve : Reserve)
    (amount : I128) {afterUser : User} {afterReserve : Reserve}
    (run : User.remove_collateral user env reserve amount = ok (afterUser, afterReserve)) :
    balance afterUser.positions.collateral reserve.config.index =
      balance user.positions.collateral reserve.config.index - amount.val ∧
    afterReserve.data.b_supply.val = reserve.data.b_supply.val - amount.val := by
  unfold User.remove_collateral at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨before, readBefore, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨next, nextOk, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨entries, mapOk, run⟩ := bind_ok_inv run
  obtain ⟨_, totalOk, run⟩ := bind_ok_inv run
  simp at run
  obtain ⟨rfl, rfl⟩ := run
  have beforeVal : before.val = balance user.positions.collateral reserve.config.index := by
    apply congrArg IScalar.val
    simpa [User.get_collateral, Map.get, balance] using readBefore.symm
  have nextVal := sub_ok_val nextOk
  constructor
  · rw [← beforeVal, ← nextVal]
    split at mapOk
    · rename_i hZero
      simp [Map.remove] at mapOk
      rw [← mapOk, hZero]
      simp [balance, lookup_erase_self, core.option.Option.unwrap_or]
    · simp [Map.set] at mapOk
      rw [← mapOk]
      simp [balance, Map.lookup, core.option.Option.unwrap_or]
  · exact sub_ok_val totalOk

/-- Exact change to this position and its reserve total, on success. -/
theorem add_liabilities_delta (user : User) (env : Env) (reserve : Reserve)
    (amount : I128) {afterUser : User} {afterReserve : Reserve}
    (run : User.add_liabilities user env reserve amount = ok (afterUser, afterReserve)) :
    balance afterUser.positions.liabilities reserve.config.index =
      balance user.positions.liabilities reserve.config.index + amount.val ∧
    afterReserve.data.d_supply.val = reserve.data.d_supply.val + amount.val := by
  unfold User.add_liabilities at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨before, readBefore, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨next, nextOk, run⟩ := bind_ok_inv run
  obtain ⟨entries, mapOk, run⟩ := bind_ok_inv run
  obtain ⟨_, totalOk, run⟩ := bind_ok_inv run
  simp at run
  obtain ⟨rfl, rfl⟩ := run
  have beforeVal : before.val = balance user.positions.liabilities reserve.config.index := by
    apply congrArg IScalar.val
    simpa [User.get_liabilities, Map.get, balance] using readBefore.symm
  have nextVal := add_ok_val nextOk
  constructor
  · rw [← beforeVal, ← nextVal]
    simp [Map.set] at mapOk
    rw [← mapOk]
    simp [balance, Map.lookup, core.option.Option.unwrap_or]
  · exact add_ok_val totalOk

/-- Exact change to this position and its reserve total, on success. -/
theorem remove_liabilities_delta (user : User) (env : Env) (reserve : Reserve)
    (amount : I128) {afterUser : User} {afterReserve : Reserve}
    (run : User.remove_liabilities user env reserve amount = ok (afterUser, afterReserve)) :
    balance afterUser.positions.liabilities reserve.config.index =
      balance user.positions.liabilities reserve.config.index - amount.val ∧
    afterReserve.data.d_supply.val = reserve.data.d_supply.val - amount.val := by
  unfold User.remove_liabilities at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨before, readBefore, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨next, nextOk, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨entries, mapOk, run⟩ := bind_ok_inv run
  obtain ⟨_, totalOk, run⟩ := bind_ok_inv run
  simp at run
  obtain ⟨rfl, rfl⟩ := run
  have beforeVal : before.val = balance user.positions.liabilities reserve.config.index := by
    apply congrArg IScalar.val
    simpa [User.get_liabilities, Map.get, balance] using readBefore.symm
  have nextVal := sub_ok_val nextOk
  constructor
  · rw [← beforeVal, ← nextVal]
    split at mapOk
    · rename_i hZero
      simp [Map.remove] at mapOk
      rw [← mapOk, hZero]
      simp [balance, lookup_erase_self, core.option.Option.unwrap_or]
    · simp [Map.set] at mapOk
      rw [← mapOk]
      simp [balance, Map.lookup, core.option.Option.unwrap_or]
  · exact sub_ok_val totalOk

/-- If the initial reserve reconciles, adding supply does not create a gap to this position. -/
theorem add_supply_preserves_reconciliation (user : User) (env : Env) (reserve : Reserve)
    (amount : I128) {afterUser : User} {afterReserve : Reserve}
    (run : User.add_supply user env reserve amount = ok (afterUser, afterReserve)) :
    afterReserve.data.b_supply.val - balance afterUser.positions.supply reserve.config.index =
      reserve.data.b_supply.val - balance user.positions.supply reserve.config.index := by
  obtain ⟨userDelta, reserveDelta⟩ := add_supply_delta user env reserve amount run
  omega

#assert_module_standard_axioms

end BlendAccountingProof
