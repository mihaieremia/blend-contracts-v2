import Aeneas

/-- Only modeled effects are retained in the in-memory projection. -/
abbrev soroban_sdk_aeneas_shim.Env := Unit
abbrev soroban_sdk_aeneas_shim.Address := Aeneas.Std.U32
abbrev soroban_sdk_aeneas_shim.VecIter (T : Type u) := List T
abbrev soroban_sdk_aeneas_shim.Map (K : Type u) (V : Type v) := List (K × V)
