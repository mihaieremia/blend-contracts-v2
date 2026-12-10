import BlendLiquidation
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result
open blend_liquidation_audit

namespace BlendLiquidationProof

theorem auction_type_dispatch (env : soroban_sdk_aeneas_shim.Env) :
    auction.AuctionType.from_u32 env 0#u32 = ok .UserLiquidation ∧
    auction.AuctionType.from_u32 env 1#u32 = ok .BadDebtAuction ∧
    auction.AuctionType.from_u32 env 2#u32 = ok .InterestAuction := by
  exact ⟨rfl, rfl, rfl⟩

theorem auction_type_rejects_unknown (env : soroban_sdk_aeneas_shim.Env) (kind : Std.U32)
    (not_user : kind ≠ 0#u32) (not_bad_debt : kind ≠ 1#u32)
    (not_interest : kind ≠ 2#u32) :
    auction.AuctionType.from_u32 env kind = fail .panic := by
  unfold auction.AuctionType.from_u32
  split
  · exact (not_user rfl).elim
  · exact (not_bad_debt rfl).elim
  · exact (not_interest rfl).elim
  · rfl

theorem fill_rejects_outside_range (env : soroban_sdk_aeneas_shim.Env)
    (quote : auction.AuctionData) (percent : Std.U64)
    (invalid : percent = 0#u64 ∨ 100#u64 < percent) :
    auction.scale_auction env quote percent = fail .assertionFailure := by
  rcases invalid with rfl | high
  · simp [auction.scale_auction, massert]
  · simp [auction.scale_auction, massert, high]

theorem successful_scale_has_percent_in_range (env : soroban_sdk_aeneas_shim.Env)
    (quote : auction.AuctionData) (percent : Std.U64)
    (scaled : auction.AuctionData × Option auction.AuctionData)
    (success : auction.scale_auction env quote percent = ok scaled) :
    1 ≤ percent.val ∧ percent.val ≤ 100 := by
  have reject (invalid : percent = 0#u64 ∨ 100#u64 < percent) : False := by
    have result := fill_rejects_outside_range env quote percent invalid
    rw [success] at result
    exact ok_not_fail result
  have nonzero : percent.val ≠ 0 := by
    intro hz
    exact reject (Or.inl (UScalar.eq_of_val_eq hz))
  have upper : ¬ 100 < percent.val := by
    intro exceeds
    exact reject (Or.inr exceeds)
  omega

theorem fill_rejects_self (env : soroban_sdk_aeneas_shim.Env)
    (pool : audit_pool.Pool) (kind : Std.U32) (filler : audit_pool.User) (percent : Std.U64) :
    auction.fill env pool kind filler.address filler percent = fail .assertionFailure := by
  simp [auction.fill, soroban_sdk_aeneas_shim.Address.Insts.CoreCloneClone.clone,
    soroban_sdk_aeneas_shim.Address.Insts.CoreCmpPartialEqAddress.eq, massert]

#assert_module_standard_axioms

end BlendLiquidationProof
