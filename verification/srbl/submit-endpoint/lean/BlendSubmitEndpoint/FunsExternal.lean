import BlendSubmitEndpoint.Types

open Aeneas Aeneas.Std Result
open SorobanLeanAeneas BlendSubmitHost

namespace blend_submit_ports

noncomputable section

def extend_instance (env : Env) : Result Env := HostBridge.extendInstanceTtl env 518400 535680

def require_auth (env : Env) (address : Party) : Result Env :=
  HostBridge.requireAuth env (.contract address)

def current_contract_address (env : Env) : Result Party := ok env.ctx.contractId

def prepare := BlendSubmitHost.prepare

def validate := BlendSubmitHost.validate

def settle_direct (env : Env) (plan : Plan) (spender receiver : Party) : Result Env :=
  BlendTokenMovesProof.settlePrepared env plan.actions spender receiver false

def settle_allowance (env : Env) (plan : Plan) (spender receiver : Party) : Result Env :=
  BlendTokenMovesProof.settlePrepared env plan.actions spender receiver true

def commit_reserve (env : Env) (plan : Plan) : Result Env :=
  BlendHostStorage.commitReserve env (.contract plan.asset) plan.nextReserve

def commit_positions (env : Env) (owner : Party) (plan : Plan) : Result Env :=
  BlendHostStorage.commitPosition env (.contract owner) plan.nextPositions

def positions (plan : Plan) : Result Positions := ok plan.nextPositions

end
end blend_submit_ports
