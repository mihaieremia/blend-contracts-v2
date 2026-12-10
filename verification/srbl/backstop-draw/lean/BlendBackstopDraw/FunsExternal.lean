import BlendBackstopDraw.Types

open Aeneas Aeneas.Std Result BlendDrawModel

def core.num.I128.is_negative (amount : I128) : Result Bool := ok (decide (amount.val < 0))

namespace blend_draw_ports

-- TTL changes are outside the projection of balances and events.
def extend_instance (env : State) : Result State := ok env

def require_auth (env : State) (account : Address) : Result State :=
  if env.authorized account then ok env else fail .panic

def get_balance (env : State) (pool : Address) : Result PoolBalance := ok (env.poolBalance pool)

def set_balance (env : State) (pool : Address) (balance : PoolBalance) : Result State :=
  if env.writable pool then
    ok { env with poolBalance := Function.update env.poolBalance pool balance }
  else fail .panic

def get_backstop_token (env : State) : Result Address := ok env.lpToken

def current_contract_address (env : State) : Result Address := ok env.backstop

/-- Model a successful Comet LP transfer as a debit and credit in the same token. -/
def transfer (env : State) (token source dest : Address) (amount : I128) : Result State :=
  if 0 ≤ amount.val ∧ amount.val ≤ env.tokenBalance token source then
    if source = dest then ok env
    else
      let balances := env.tokenBalance token
      let received := balances dest + amount.val
      if received ≤ I128.max then
        let debit := Function.update balances source (balances source - amount.val)
        let credit := Function.update debit dest received
        ok { env with tokenBalance := Function.update env.tokenBalance token credit }
      else fail .panic
  else fail .panic

def emit_draw (env : State) (pool recipient : Address) (amount : I128) : Result State :=
  ok { env with events := env.events ++ [(pool, recipient, amount)] }

end blend_draw_ports
