import Aeneas

open Aeneas.Std

namespace soroban_sdk_aeneas_shim

abbrev Address := U32
abbrev VecIter (T : Type u) := List T
abbrev Map (K : Type u) (V : Type v) := List (K × V)
abbrev Shares := Map U32 I128

/-- Load and store observations in the partial settlement projection. -/
structure Env where
  user : Address
  before : Shares × Shares × Shares
  expected : Shares × Shares × Shares

end soroban_sdk_aeneas_shim
