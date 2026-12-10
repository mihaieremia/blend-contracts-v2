import BlendShares
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result
open SorobanLeanAeneas.Rounding
open blend_shares_audit

namespace BlendSharesProof

private theorem scale_pos : 0 < SCALAR_12.val := by
  simp [SCALAR_12]

/-- Supply shares are valued down at the current bToken conversion rate. -/
theorem b_to_asset_floor {r : Reserve} {e : soroban_sdk.env.Env} {shares assets : Std.I128}
    (h : r.to_asset_from_b_token e shares = ok assets) :
    IsFloor (shares.val * r.data.b_rate.val) SCALAR_12.val assets.val :=
  I128FixedPoint.mul_div_floor_spec scale_pos h

/-- Debt shares are valued up at the current dToken conversion rate. -/
theorem d_to_asset_ceil {r : Reserve} {e : soroban_sdk.env.Env} {shares assets : Std.I128}
    (h : r.to_asset_from_d_token e shares = ok assets) :
    IsCeil (shares.val * r.data.d_rate.val) SCALAR_12.val assets.val :=
  I128FixedPoint.mul_div_ceil_spec scale_pos h

theorem asset_to_b_floor {r : Reserve} {e : soroban_sdk.env.Env} {assets shares : Std.I128}
    (rate : 0 < r.data.b_rate.val) (h : r.to_b_token_down e assets = ok shares) :
    IsFloor (assets.val * SCALAR_12.val) r.data.b_rate.val shares.val :=
  I128FixedPoint.mul_div_floor_spec rate h

theorem asset_to_b_ceil {r : Reserve} {e : soroban_sdk.env.Env} {assets shares : Std.I128}
    (rate : 0 < r.data.b_rate.val) (h : r.to_b_token_up e assets = ok shares) :
    IsCeil (assets.val * SCALAR_12.val) r.data.b_rate.val shares.val :=
  I128FixedPoint.mul_div_ceil_spec rate h

theorem asset_to_d_floor {r : Reserve} {e : soroban_sdk.env.Env} {assets shares : Std.I128}
    (rate : 0 < r.data.d_rate.val) (h : r.to_d_token_down e assets = ok shares) :
    IsFloor (assets.val * SCALAR_12.val) r.data.d_rate.val shares.val :=
  I128FixedPoint.mul_div_floor_spec rate h

theorem asset_to_d_ceil {r : Reserve} {e : soroban_sdk.env.Env} {assets shares : Std.I128}
    (rate : 0 < r.data.d_rate.val) (h : r.to_d_token_up e assets = ok shares) :
    IsCeil (assets.val * SCALAR_12.val) r.data.d_rate.val shares.val :=
  I128FixedPoint.mul_div_ceil_spec rate h

private theorem floor_ceil_gap {num rate down up : Int} (positive : 0 < rate)
    (floor : IsFloor num rate down) (ceil : IsCeil num rate up) :
    down ≤ up ∧ up ≤ down + 1 := by
  refine ⟨isFloor_le_isCeil positive floor ceil, ?_⟩
  by_contra tooLarge
  have hOrder : down + 1 ≤ up - 1 := by omega
  have hMultiply := Int.mul_le_mul_of_nonneg_right hOrder (Int.le_of_lt positive)
  have hFloor := floor.2
  have hCeil := ceil.1
  omega

theorem b_token_rounding_gap {r : Reserve} {e : soroban_sdk.env.Env} {assets down up : Std.I128}
    (rate : 0 < r.data.b_rate.val) (hDown : r.to_b_token_down e assets = ok down)
    (hUp : r.to_b_token_up e assets = ok up) :
    down.val ≤ up.val ∧ up.val ≤ down.val + 1 :=
  floor_ceil_gap rate (asset_to_b_floor rate hDown) (asset_to_b_ceil rate hUp)

theorem d_token_rounding_gap {r : Reserve} {e : soroban_sdk.env.Env} {assets down up : Std.I128}
    (rate : 0 < r.data.d_rate.val) (hDown : r.to_d_token_down e assets = ok down)
    (hUp : r.to_d_token_up e assets = ok up) :
    down.val ≤ up.val ∧ up.val ≤ down.val + 1 :=
  floor_ceil_gap rate (asset_to_d_floor rate hDown) (asset_to_d_ceil rate hUp)

theorem b_floor_roundtrip_le {r : Reserve} {e : soroban_sdk.env.Env} {assets shares out : Std.I128}
    (rate : 0 < r.data.b_rate.val) (mint : r.to_b_token_down e assets = ok shares)
    (redeem : r.to_asset_from_b_token e shares = ok out) :
    out.val ≤ assets.val := by
  have quoteBound := (asset_to_b_floor rate mint).1
  have redeemBound := (b_to_asset_floor redeem).1
  have scaled := Int.le_trans redeemBound quoteBound
  exact Int.le_of_mul_le_mul_right scaled scale_pos

theorem d_ceil_roundtrip_ge {r : Reserve} {e : soroban_sdk.env.Env} {assets shares out : Std.I128}
    (rate : 0 < r.data.d_rate.val) (mint : r.to_d_token_up e assets = ok shares)
    (redeem : r.to_asset_from_d_token e shares = ok out) :
    assets.val ≤ out.val := by
  have quoteBound := (asset_to_d_ceil rate mint).2
  have redeemBound := (d_to_asset_ceil redeem).2
  have scaled := Int.le_trans quoteBound redeemBound
  exact Int.le_of_mul_le_mul_right scaled scale_pos

#assert_module_standard_axioms

end BlendSharesProof
