import BlendAmount.Types

open Aeneas Aeneas.Std Result

/-- The signed comparison used by Rust's `i128::is_negative`. -/
def core.num.I128.is_negative (amount : Std.I128) : Result Bool :=
  ok (decide (amount.val < 0))
