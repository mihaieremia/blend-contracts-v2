import BlendAmount
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result

namespace BlendAmountProof

/-- The extracted guard returns the assertion result for the sign of the input. -/
theorem guard_matches_sign (env : soroban_sdk_aeneas_shim.Env) (amount : Std.I128) :
    blend_amount_audit.validator.require_nonnegative env amount =
      massert (¬ decide (amount.val < 0)) := by
  simp [blend_amount_audit.validator.require_nonnegative, core.num.I128.is_negative, bind_ok]

/-- The guard permits exactly the nonnegative signed 128-bit amounts. -/
theorem success_iff_nonnegative (env : soroban_sdk_aeneas_shim.Env) (amount : Std.I128) :
    blend_amount_audit.validator.require_nonnegative env amount = ok () ↔ 0 ≤ amount.val := by
  rw [guard_matches_sign, massert_ok]
  rw [decide_eq_true_eq]
  omega

/-- Negative input terminates the extracted call instead of returning success. -/
theorem negative_amount_fails (env : soroban_sdk_aeneas_shim.Env) (amount : Std.I128)
    (negative : amount.val < 0) :
    blend_amount_audit.validator.require_nonnegative env amount = fail .assertionFailure := by
  simp [guard_matches_sign, negative]

#assert_module_standard_axioms

end BlendAmountProof
