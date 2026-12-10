import BlendPreparation
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result
open SorobanLeanAeneas.Rounding
open blend_preparation_audit

namespace BlendPreparationProof

open soroban_sdk_aeneas_shim (Map Vec VecIter)

abbrev Shares := Map U32 I128

noncomputable def shareAt (entries : Shares) (index : U32) : I128 :=
  core.option.Option.unwrap_or (Map.lookup entries index) 0#i128

def startPool (status : U32) (reserve : Reserve) : Pool :=
  ⟨⟨status⟩, [], [], reserve⟩

/-- Runs the extracted dispatcher on one raw request and an initially empty cache. -/
noncomputable def prepare (status : U32) (reserve : Reserve) (user : User) (request : Request) :
    Result (Actions × Pool × User) :=
  build_actions_from_request () (startPool status reserve) user [request]

/-- Shares issued by the production supply conversion under the fixed-point model. -/
noncomputable def quoteSupply (amount rate : I128) : Result I128 :=
  I128FixedPoint.mul_div_floor () amount constants.SCALAR_12 rate

def withSupplyTotal (reserve : Reserve) (total : I128) : Reserve :=
  {reserve with data := {reserve.data with b_supply := total}}

noncomputable def withUserSupply (user : User) (index : U32) (shares : I128) : User :=
  {user with positions := {user.positions with supply :=
    (index, shares) :: user.positions.supply.filter (fun entry => by
      classical exact decide (entry.1 ≠ index))}}

def supplyActions (asset : U32) (amount : I128) : Actions :=
  ⟨[(asset, amount)], [], false, []⟩

def supplyPool (status : U32) (reserve : Reserve) (total : I128) : Pool :=
  { startPool status reserve with
    reserves := [(reserve.asset, withSupplyTotal reserve total)]
    reserves_to_store := [reserve.asset] }

private theorem load_selected (status : U32) (reserve : Reserve) :
    Pool.load_reserve (startPool status reserve) () reserve.asset true =
      ok (reserve, { startPool status reserve with reserves_to_store := [reserve.asset] }) := by
  simp [Pool.load_reserve, startPool, Vec.contains, Vec.push_back, Map.get, Map.lookup,
    core.clone.impls.CloneU32.clone, bind_ok, lift, massert,
    Reserve.Insts.CoreCloneClone.clone, ReserveConfig.Insts.CoreCloneClone.clone,
    ReserveData.Insts.CoreCloneClone.clone, core.clone.impls.CloneI128.clone,
    core.clone.impls.CloneU64.clone, core.clone.impls.CloneBool.clone]

private theorem supply_status (status : U32) (reserve : Reserve) (allowed : status ≤ 3#u32) :
    Pool.require_action_allowed (startPool status reserve) () 0#u32 = ok () := by
  have high : ¬ 3 < status.val := not_lt.mpr allowed
  simp [Pool.require_action_allowed, startPool, massert, bind_ok, high]

private theorem success_of_spec {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ value, m = ok value ∧ p value := by
  cases m using Result.cases
  case ret value => exact ⟨value, rfl, (WP.spec_ok value).mp h⟩
  case vis => simp at h
  case div => simp at h

private theorem add_zero (amount : I128) : amount + 0#i128 = ok amount := by
  obtain ⟨out, run, value⟩ := success_of_spec
    (I128.add_spec (x := amount) (y := 0#i128) (by scalar_tac) (by scalar_tac))
  have same : out = amount := IScalar.eq_of_val_eq (by simpa using value)
  simpa [same] using run

private theorem once {α β : Type} (body : α → Result (ControlFlow α β))
    (start following : α) (output : β)
    (first : body start = ok (.cont following))
    (last : body following = ok (.done output)) : loop body start = ok output := by
  rw [loop.eq_1, first, bind_ok]
  change loop body following = _
  rw [loop.eq_1, last, bind_ok]

/-- Successful checked arithmetic, status and cap gates construct an exact preparation result. -/
theorem prepare_supply_exact
    (status : U32) (reserve : Reserve) (user : User) (amount : I128)
    (minted userShares reserveShares priorTotal supplyAssets : I128) (emis2 emisIndex : U32)
    (market : status ≤ 3#u32) (enabled : reserve.config.enabled = true)
    (nonnegative : 0 ≤ amount.val) (positiveMint : 0 < minted.val)
    (floorMint : quoteSupply amount reserve.data.b_rate = ok minted)
    (combinedShares : shareAt user.positions.collateral reserve.config.index +
      shareAt user.positions.supply reserve.config.index = ok priorTotal)
    (emissionIndexEven : reserve.config.index * 2#u32 = ok emis2)
    (emissionIndexOdd : emis2 + 1#u32 = ok emisIndex)
    (addUser : shareAt user.positions.supply reserve.config.index + minted = ok userShares)
    (addReserve : reserve.data.b_supply + minted = ok reserveShares)
    (calculateCap : I128FixedPoint.mul_div_floor () reserveShares reserve.data.b_rate constants.SCALAR_12 =
      ok supplyAssets)
    (withinCap : supplyAssets ≤ reserve.config.supply_cap) :
    prepare status reserve user ⟨0#u32, reserve.asset, amount⟩ =
      ok (supplyActions reserve.asset amount, supplyPool status reserve reserveShares,
        withUserSupply user reserve.config.index userShares) := by
  let request : Request := ⟨0#u32, reserve.asset, amount⟩
  let actions : Actions := ⟨[], [], false, []⟩
  have startActions : Actions.new () = ok actions := by
    simp [actions, Actions.new, Map.new, Vec.new, bind_ok]
  have addPosition : User.add_supply user () reserve minted =
      ok (withUserSupply user reserve.config.index userShares, withSupplyTotal reserve reserveShares) := by
    have mint : ¬ minted.val ≤ 0 := not_le.mpr positiveMint
    simp only [shareAt] at combinedShares addUser
    simp [User.add_supply, User.get_supply, User.get_total_supply, User.get_collateral,
      User.update_b_emissions, emissions.update_emissions, Map.get, Map.set,
      withUserSupply, withSupplyTotal, bind_ok, massert, mint, combinedShares,
      emissionIndexEven, emissionIndexOdd, addUser, addReserve]
  have gross : Actions.add_for_spender_transfer actions reserve.asset amount =
      ok (supplyActions reserve.asset amount) := by
    simp [Actions.add_for_spender_transfer, actions, supplyActions, Map.get, Map.lookup,
      Map.set, core.option.Option.unwrap_or, core.clone.impls.CloneU32.clone, bind_ok, lift, add_zero]
  have apply : apply_supply () actions (startPool status reserve) user request =
      ok (minted, supplyActions reserve.asset amount, supplyPool status reserve reserveShares,
        withUserSupply user reserve.config.index userShares) := by
    have cap : supplyAssets.val ≤ reserve.config.supply_cap.val := withinCap
    change I128FixedPoint.mul_div_floor () amount constants.SCALAR_12 reserve.data.b_rate = ok minted at floorMint
    simp [apply_supply, request, load_selected, Reserve.require_action_allowed, enabled,
      Reserve.to_b_token_down, I128.Insts.Blend_preparation_auditSorobanFixedPoint.fixed_div_floor,
      preparation_ports.fixed_div_floor, floorMint, addPosition, withSupplyTotal,
      gross, Reserve.total_supply, Reserve.to_asset_from_b_token,
      I128.Insts.Blend_preparation_auditSorobanFixedPoint.fixed_mul_floor,
      preparation_ports.fixed_mul_floor, calculateCap, cap, Pool.cache_reserve, lift,
      core.clone.impls.CloneU32.clone, Map.set, supplyPool, bind_ok, massert]
    simp [startPool]
  change build_actions_from_request () (startPool status reserve) user [request] = _
  unfold build_actions_from_request
  simp only [startActions, Vec.iter, bind_ok]
  unfold build_actions_from_request_loop
  apply once _ _ ([], supplyPool status reserve reserveShares,
    withUserSupply user reserve.config.index userShares, supplyActions reserve.asset amount)
  · have positiveRequest : ¬ amount.val < 0 := not_lt.mpr nonnegative
    have checkAmount : validator.require_nonnegative () amount = ok () := by
      simp [validator.require_nonnegative, core.num.I128.is_negative, positiveRequest, massert]
    have decodeSupply : RequestType.from_u32 () 0#u32 = ok .Supply := rfl
    simp [build_actions_from_request_loop.body, VecIter.Insts.CoreIterTraitsIteratorIterator.next,
      bind_ok, lift, request, checkAmount, supply_status status reserve market,
      decodeSupply, apply, PoolEvents.supply]
  · simp [build_actions_from_request_loop.body, VecIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok]

def mintValue (amount rate : I128) : Int :=
  (amount.val * 1000000000000) / rate.val

def sharesValue (reserve : Reserve) (amount : I128) : Int :=
  reserve.data.b_supply.val + mintValue amount reserve.data.b_rate

def capValue (reserve : Reserve) (amount : I128) : Int :=
  (sharesValue reserve amount * reserve.data.b_rate.val) / 1000000000000

def fitsI128 (x : Int) : Prop := -2^127 ≤ x ∧ x < 2^127

theorem quote_supply_from_bounds (amount rate : I128) (positive : 0 < rate.val)
    (fits : fitsI128 (mintValue amount rate)) :
    ∃ minted, quoteSupply amount rate = ok minted ∧ minted.val = mintValue amount rate := by
  obtain ⟨result, floorOk, _, value, _⟩ :=
    I128FixedPoint.mul_div_floor_phantom_overflow_total () amount constants.SCALAR_12 rate positive
      (by simpa [mintValue, constants.SCALAR_12] using fits.1)
      (by simpa [mintValue, constants.SCALAR_12] using fits.2)
  exact ⟨result, floorOk, by simpa [mintValue, constants.SCALAR_12] using value⟩

private theorem add_fits (left right : I128) (fits : fitsI128 (left.val + right.val)) :
    ∃ out, left + right = ok out ∧ out.val = left.val + right.val := by
  obtain ⟨out, run, value⟩ := success_of_spec (I128.add_spec (x := left) (y := right)
    (by simpa [I128.min, I128.numBits, IScalarTy.numBits] using fits.1)
    (by have bound := fits.2; simp [I128.max, I128.numBits, IScalarTy.numBits]; omega))
  exact ⟨out, run, value⟩

theorem supply_marks_exact_gross_and_poststate (status : U32) (reserve : Reserve) (user : User)
    (amount userShares reserveShares : I128) :
    let actions := supplyActions reserve.asset amount
    let finalPool := supplyPool status reserve reserveShares
    let finalUser := withUserSupply user reserve.config.index userShares
    actions.spender_transfer = [(reserve.asset, amount)] ∧ actions.pool_transfer = [] ∧
    finalPool.reserves_to_store = [reserve.asset] ∧
    finalPool.reserves = [(reserve.asset, withSupplyTotal reserve reserveShares)] ∧
    shareAt finalUser.positions.supply reserve.config.index = userShares ∧
    finalUser.positions.collateral = user.positions.collateral ∧
    finalUser.positions.liabilities = user.positions.liabilities ∧
    (withSupplyTotal reserve reserveShares).data.d_supply = reserve.data.d_supply := by
  simp [supplyActions, supplyPool, withUserSupply, withSupplyTotal, shareAt, Map.lookup,
    core.option.Option.unwrap_or]

/-- Every input satisfying these numerical conditions constructs a successful
    production preparation trace, without supplying prepared outputs. -/
theorem prepare_supply_from_bounds
    (status : U32) (reserve : Reserve) (user : User) (amount : I128)
    (market : status ≤ 3#u32) (enabled : reserve.config.enabled = true)
    (nonnegative : 0 ≤ amount.val) (positiveRate : 0 < reserve.data.b_rate.val)
    (mintFits : fitsI128 (mintValue amount reserve.data.b_rate))
    (positiveMint : 0 < mintValue amount reserve.data.b_rate)
    (combinedFits : fitsI128 ((shareAt user.positions.collateral reserve.config.index).val +
      (shareAt user.positions.supply reserve.config.index).val))
    (indexFits : reserve.config.index.val * 2 + 1 ≤ U32.max)
    (userFits : fitsI128 ((shareAt user.positions.supply reserve.config.index).val +
      mintValue amount reserve.data.b_rate))
    (reserveFits : fitsI128 (sharesValue reserve amount))
    (capFits : fitsI128 (capValue reserve amount))
    (withinCap : capValue reserve amount ≤ reserve.config.supply_cap.val) :
    ∃ minted userShares reserveShares : I128,
      quoteSupply amount reserve.data.b_rate = ok minted ∧
      minted.val = mintValue amount reserve.data.b_rate ∧
      userShares.val = (shareAt user.positions.supply reserve.config.index).val + minted.val ∧
      reserveShares.val = sharesValue reserve amount ∧
      prepare status reserve user ⟨0#u32, reserve.asset, amount⟩ =
        ok (supplyActions reserve.asset amount, supplyPool status reserve reserveShares,
          withUserSupply user reserve.config.index userShares) := by
  obtain ⟨minted, checkedMint, mintEq⟩ :=
    quote_supply_from_bounds amount reserve.data.b_rate positiveRate mintFits
  obtain ⟨combined, combineOk, _⟩ := add_fits
    (shareAt user.positions.collateral reserve.config.index)
    (shareAt user.positions.supply reserve.config.index) combinedFits
  have emissionMulBound : reserve.config.index.val * (2#u32 : U32).val ≤ U32.max := by
    change reserve.config.index.val * 2 ≤ U32.max
    omega
  obtain ⟨emis2, checkedMul, emis2Eq⟩ := success_of_spec (U32.mul_spec emissionMulBound)
  have emissionAddBound : emis2.val + (1#u32 : U32).val ≤ U32.max := by
    simpa [emis2Eq] using indexFits
  obtain ⟨emisIndex, checkedAdd, _⟩ := success_of_spec (U32.add_spec emissionAddBound)
  obtain ⟨userShares, userRun, userValue⟩ :=
    add_fits (shareAt user.positions.supply reserve.config.index) minted (by simpa [mintEq] using userFits)
  obtain ⟨reserveShares, reserveRun, reserveSum⟩ :=
    add_fits reserve.data.b_supply minted (by simpa [mintEq, sharesValue] using reserveFits)
  have reserveValue : reserveShares.val = sharesValue reserve amount := by
    simpa [mintEq, sharesValue] using reserveSum
  have positiveScale : 0 < constants.SCALAR_12.val := by simp [constants.SCALAR_12]
  obtain ⟨assets, checkedCap, _, capEq, _⟩ :=
    I128FixedPoint.mul_div_floor_phantom_overflow_total () reserveShares reserve.data.b_rate
      constants.SCALAR_12 positiveScale
      (by simpa [reserveValue, capValue, constants.SCALAR_12] using capFits.1)
      (by simpa [reserveValue, capValue, constants.SCALAR_12] using capFits.2)
  have capNumeral : assets.val = capValue reserve amount := by
    simpa [reserveValue, capValue, constants.SCALAR_12] using capEq
  have checkedLimit : assets ≤ reserve.config.supply_cap := by
    change assets.val ≤ reserve.config.supply_cap.val
    simpa [capNumeral] using withinCap
  exact ⟨minted, userShares, reserveShares, checkedMint, mintEq, userValue, reserveValue,
    prepare_supply_exact status reserve user amount minted userShares reserveShares combined
      assets emis2 emisIndex market enabled nonnegative (mintEq ▸ positiveMint) checkedMint
      combineOk checkedMul checkedAdd userRun reserveRun checkedCap checkedLimit⟩

#assert_module_standard_axioms

end BlendPreparationProof
