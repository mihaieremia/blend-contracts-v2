import BlendSettlement
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result
open blend_settlement_audit pool_model pool_model.user

namespace BlendSettlementProof

abbrev Env := soroban_sdk_aeneas_shim.Env
open soroban_sdk_aeneas_shim (Address Map)

theorem partial_fill_pipeline (env : Env) (pool : Pool) (quote : AuctionData)
    (user : Address) (filler : User) :
    liquidate.fill_user_liq_auction env pool quote user filler false =
      (do
        let borrower ← User.load env user
        let (borrowerAfter, poolAfterRemoval) ←
          User.rm_positions borrower env pool quote.lot quote.bid
        let (fillerAfter, finalPool) ←
          User.add_positions filler env poolAfterRemoval quote.lot quote.bid
        User.store borrowerAfter env
        ok (finalPool, fillerAfter)) := by
  simp [liquidate.fill_user_liq_auction, Map.Insts.CoreCloneClone.clone, bind_ok]

theorem selected_reserve_load (env : Env) (pool : Pool) :
    Pool.load_reserve pool env pool.reserve.asset true = ok (pool.reserve, pool) := by
  simp [Pool.load_reserve, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    soroban_sdk_aeneas_shim.Address.Insts.CoreCmpPartialEqAddress.eq,
    Reserve.Insts.CoreCloneClone.clone, ReserveConfig.Insts.CoreCloneClone.clone,
    ReserveData.Insts.CoreCloneClone.clone,
    soroban_sdk_aeneas_shim.Address.Insts.CoreCloneClone.clone, lift, bind_ok, massert]

theorem store_arguments_match (env : Env) (user : User)
    (written : User.store user env = ok ()) :
    user.address = env.user ∧
      (user.positions.liabilities, user.positions.collateral, user.positions.supply) =
        env.expected := by
  simpa [User.store, storage.set_user_positions, settlement_ports.store_positions, massert_ok] using written

abbrev Shares := Map U32 I128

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

theorem add_collateral_delta (user : User) (env : Env) (reserve : Reserve)
    (amount : I128) {afterUser : User} {afterReserve : Reserve}
    (run : User.add_collateral user env reserve amount = ok (afterUser, afterReserve)) :
    balance afterUser.positions.collateral reserve.config.index =
      balance user.positions.collateral reserve.config.index + amount.val ∧
    afterReserve.data.b_supply.val = reserve.data.b_supply.val + amount.val ∧
    afterReserve.data.d_supply = reserve.data.d_supply ∧
    afterUser.positions.liabilities = user.positions.liabilities ∧
    afterReserve.config = reserve.config ∧ afterReserve.asset = reserve.asset := by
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
  · exact ⟨add_ok_val totalOk, rfl, rfl, rfl, rfl⟩

/-- Exact change to this position and its reserve total, on success. -/
theorem remove_collateral_delta (user : User) (env : Env) (reserve : Reserve)
    (amount : I128) {afterUser : User} {afterReserve : Reserve}
    (run : User.remove_collateral user env reserve amount = ok (afterUser, afterReserve)) :
    balance afterUser.positions.collateral reserve.config.index =
      balance user.positions.collateral reserve.config.index - amount.val ∧
    afterReserve.data.b_supply.val = reserve.data.b_supply.val - amount.val ∧
    afterReserve.data.d_supply = reserve.data.d_supply ∧
    afterUser.positions.liabilities = user.positions.liabilities ∧
    afterReserve.config = reserve.config ∧ afterReserve.asset = reserve.asset := by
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
  · exact ⟨sub_ok_val totalOk, rfl, rfl, rfl, rfl⟩

/-- Exact change to this position and its reserve total, on success. -/
theorem add_liabilities_delta (user : User) (env : Env) (reserve : Reserve)
    (amount : I128) {afterUser : User} {afterReserve : Reserve}
    (run : User.add_liabilities user env reserve amount = ok (afterUser, afterReserve)) :
    balance afterUser.positions.liabilities reserve.config.index =
      balance user.positions.liabilities reserve.config.index + amount.val ∧
    afterReserve.data.d_supply.val = reserve.data.d_supply.val + amount.val ∧
    afterReserve.data.b_supply = reserve.data.b_supply ∧
    afterUser.positions.collateral = user.positions.collateral ∧
    afterReserve.config = reserve.config ∧ afterReserve.asset = reserve.asset := by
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
  · exact ⟨add_ok_val totalOk, rfl, rfl, rfl, rfl⟩

/-- Exact change to this position and its reserve total, on success. -/
theorem remove_liabilities_delta (user : User) (env : Env) (reserve : Reserve)
    (amount : I128) {afterUser : User} {afterReserve : Reserve}
    (run : User.remove_liabilities user env reserve amount = ok (afterUser, afterReserve)) :
    balance afterUser.positions.liabilities reserve.config.index =
      balance user.positions.liabilities reserve.config.index - amount.val ∧
    afterReserve.data.d_supply.val = reserve.data.d_supply.val - amount.val ∧
    afterReserve.data.b_supply = reserve.data.b_supply ∧
    afterUser.positions.collateral = user.positions.collateral ∧
    afterReserve.config = reserve.config ∧ afterReserve.asset = reserve.asset := by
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
  · exact ⟨sub_ok_val totalOk, rfl, rfl, rfl, rfl⟩

private theorem once {α β : Type} (body : α → Result (ControlFlow α β))
    (start next : α) (output : β)
    (first : body start = ok (.cont next))
    (last : body next = ok (.done output)) : loop body start = ok output := by
  rw [loop.eq_1, first, bind_ok]
  change loop body next = _
  rw [loop.eq_1, last, bind_ok]

/-- The selected reserve's exact four share-update operations feed the extracted
    partial liquidation, including the projected borrower write acknowledgment. -/
theorem partial_fill_single_reserve
    (env : Env) (initial : Pool) (borrower filler : User)
    (collateral liability : I128) (block : U32)
    (borrowerMid borrowerAfter fillerMid fillerAfter : User)
    (r1 r2 r3 r4 : Reserve)
    (load : User.load env borrower.address = ok borrower)
    (colPositive : 0#i128 < collateral) (debtPositive : 0#i128 < liability)
    (asset1 : r1.asset = initial.reserve.asset) (asset2 : r2.asset = initial.reserve.asset)
    (asset3 : r3.asset = initial.reserve.asset)
    (removeCol : User.remove_collateral borrower env initial.reserve collateral = ok (borrowerMid, r1))
    (removeDebt : User.remove_liabilities borrowerMid env r1 liability = ok (borrowerAfter, r2))
    (addCol : User.add_collateral filler env r2 collateral = ok (fillerMid, r3))
    (addDebt : User.add_liabilities fillerMid env r3 liability = ok (fillerAfter, r4))
    (store : User.store borrowerAfter env = ok ()) :
    liquidate.fill_user_liq_auction env initial
      ⟨[(initial.reserve.asset, liability)], [(initial.reserve.asset, collateral)], block⟩
      borrower.address filler false = ok (⟨r4⟩, fillerAfter) := by
  let asset := initial.reserve.asset
  have hc : ¬ collateral.val ≤ 0 := not_le.mpr colPositive
  have hd : ¬ liability.val ≤ 0 := not_le.mpr debtPositive
  have rmCol : User.rm_positions_loop0 [(asset, collateral)] borrower env initial =
      ok (borrowerMid, ⟨r1⟩) := by
    unfold User.rm_positions_loop0
    apply once _ _ ([], borrowerMid, ⟨r1⟩)
    · simp [User.rm_positions_loop0.body, soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next,
        bind_ok, hc, asset, selected_reserve_load, removeCol, Pool.cache_reserve]
    · simp [User.rm_positions_loop0.body, soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok]
  have rmDebt : User.rm_positions_loop1 [(asset, liability)] borrowerMid env ⟨r1⟩ =
      ok (borrowerAfter, ⟨r2⟩) := by
    unfold User.rm_positions_loop1
    apply once _ _ ([], borrowerAfter, ⟨r2⟩)
    · have hLoad : Pool.load_reserve ⟨r1⟩ env asset true = ok (r1, ⟨r1⟩) := by
        simpa [asset, asset1] using selected_reserve_load env ⟨r1⟩
      simp [User.rm_positions_loop1.body, soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next,
        bind_ok, hd, hLoad, removeDebt, Pool.cache_reserve]
    · simp [User.rm_positions_loop1.body, soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok]
  have putCol : User.add_positions_loop0 [(asset, collateral)] filler env ⟨r2⟩ =
      ok (fillerMid, ⟨r3⟩) := by
    unfold User.add_positions_loop0
    apply once _ _ ([], fillerMid, ⟨r3⟩)
    · have hLoad : Pool.load_reserve ⟨r2⟩ env asset true = ok (r2, ⟨r2⟩) := by
        simpa [asset, asset2] using selected_reserve_load env ⟨r2⟩
      simp [User.add_positions_loop0.body, soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next,
        bind_ok, hc, hLoad, addCol, Pool.cache_reserve]
    · simp [User.add_positions_loop0.body, soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok]
  have putDebt : User.add_positions_loop1 [(asset, liability)] fillerMid env ⟨r3⟩ =
      ok (fillerAfter, ⟨r4⟩) := by
    unfold User.add_positions_loop1
    apply once _ _ ([], fillerAfter, ⟨r4⟩)
    · have hLoad : Pool.load_reserve ⟨r3⟩ env asset true = ok (r3, ⟨r3⟩) := by
        simpa [asset, asset3] using selected_reserve_load env ⟨r3⟩
      simp [User.add_positions_loop1.body, soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next,
        bind_ok, hd, hLoad, addDebt, Pool.cache_reserve]
    · simp [User.add_positions_loop1.body, soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok]
  rw [partial_fill_pipeline]
  simp [load, User.rm_positions, User.add_positions, Map.iter, bind_ok,
    rmCol, rmDebt, putCol, putDebt, store, ← show asset = initial.reserve.asset from rfl]

/-- A projected partial fill of one cached reserve moves both share balances.
    Its collateral and debt supply totals are unchanged. -/
theorem partial_fill_single_reserve_conserves_shares
    (env : Env) (initial : Pool) (borrower filler : User)
    (collateral liability : I128) (block : U32)
    (borrowerMid borrowerAfter fillerMid fillerAfter : User)
    (r1 r2 r3 r4 : Reserve)
    (load : User.load env borrower.address = ok borrower)
    (colPositive : 0#i128 < collateral) (debtPositive : 0#i128 < liability)
    (removeCol : User.remove_collateral borrower env initial.reserve collateral = ok (borrowerMid, r1))
    (removeDebt : User.remove_liabilities borrowerMid env r1 liability = ok (borrowerAfter, r2))
    (addCol : User.add_collateral filler env r2 collateral = ok (fillerMid, r3))
    (addDebt : User.add_liabilities fillerMid env r3 liability = ok (fillerAfter, r4))
    (store : User.store borrowerAfter env = ok ()) :
    let index := initial.reserve.config.index
    liquidate.fill_user_liq_auction env initial
      ⟨[(initial.reserve.asset, liability)], [(initial.reserve.asset, collateral)], block⟩
      borrower.address filler false = ok (⟨r4⟩, fillerAfter) ∧
    balance borrowerAfter.positions.collateral index =
      balance borrower.positions.collateral index - collateral.val ∧
    balance fillerAfter.positions.collateral index =
      balance filler.positions.collateral index + collateral.val ∧
    balance borrowerAfter.positions.liabilities index =
      balance borrower.positions.liabilities index - liability.val ∧
    balance fillerAfter.positions.liabilities index =
      balance filler.positions.liabilities index + liability.val ∧
    r4.data.b_supply.val = initial.reserve.data.b_supply.val ∧
    r4.data.d_supply.val = initial.reserve.data.d_supply.val := by
  obtain ⟨borrowerCol, r1b, r1d, borrowerDebtFrame, config1, asset1⟩ :=
    remove_collateral_delta borrower env initial.reserve collateral removeCol
  obtain ⟨borrowerDebt, r2d, r2b, borrowerColFrame, config2, asset2⟩ :=
    remove_liabilities_delta borrowerMid env r1 liability removeDebt
  obtain ⟨fillerCol, r3b, r3d, fillerDebtFrame, config3, asset3⟩ :=
    add_collateral_delta filler env r2 collateral addCol
  obtain ⟨fillerDebt, r4d, r4b, fillerColFrame, _, _⟩ :=
    add_liabilities_delta fillerMid env r3 liability addDebt
  constructor
  · exact partial_fill_single_reserve env initial borrower filler collateral liability block
      borrowerMid borrowerAfter fillerMid fillerAfter r1 r2 r3 r4 load colPositive debtPositive
      asset1 (asset2.trans asset1) (asset3.trans (asset2.trans asset1))
      removeCol removeDebt addCol addDebt store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [borrowerColFrame] using borrowerCol
  · simpa only [fillerColFrame, config2, config1] using fillerCol
  · simpa only [borrowerDebtFrame, config1] using borrowerDebt
  · simpa only [fillerDebtFrame, config3, config2, config1] using fillerDebt
  · rw [r4b, r3b, r2b, r1b]
    omega
  · rw [r4d, r3d, r2d, r1d]
    omega

#assert_module_standard_axioms

end BlendSettlementProof
