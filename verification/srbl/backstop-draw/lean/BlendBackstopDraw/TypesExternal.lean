import Aeneas
import SorobanLeanAeneas.Types

namespace BlendDrawModel

open Aeneas.Std

abbrev Address := SorobanLeanAeneas.Address
abbrev PoolBalance := I128 × I128 × I128

structure State where
  backstop : Address
  lpToken : Address
  poolBalance : Address → PoolBalance
  tokenBalance : Address → Address → Int
  authorized : Address → Bool
  writable : Address → Bool
  events : List (Address × Address × I128)

end BlendDrawModel

abbrev soroban_sdk_aeneas_shim.Address := BlendDrawModel.Address
abbrev soroban_sdk_aeneas_shim.Env := BlendDrawModel.State
