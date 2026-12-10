import Aeneas

open Aeneas.Std

namespace soroban_sdk_aeneas_shim

abbrev Env := U32
abbrev Address := Nat
abbrev Vec (T : Type u) := List T
abbrev VecIter (T : Type u) := List T
abbrev Map (K : Type u) (V : Type v) := List (K × V)

end soroban_sdk_aeneas_shim
