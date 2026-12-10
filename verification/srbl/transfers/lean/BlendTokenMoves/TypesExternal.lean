import Aeneas
import SorobanLean.Host.Auth

abbrev soroban_sdk_aeneas_shim.Env := Unit
abbrev soroban_sdk_aeneas_shim.Address := SorobanLean.Host.Auth.ContractId
abbrev soroban_sdk_aeneas_shim.Vec (T : Type u) := List T
abbrev soroban_sdk_aeneas_shim.VecIter (T : Type u) := List T
abbrev soroban_sdk_aeneas_shim.Map (K : Type u) (V : Type v) := List (K × V)
