import BlendBackstopDraw
import SorobanLean.ProofAudit
import SorobanLeanAeneas.ResultLemmas

open Aeneas Aeneas.Std Result BlendDrawModel
open blend_backstop_draw_audit SorobanLeanAeneas.ResultLemmas

namespace BlendBackstopDrawProof

private def currentBalance (env : State) (pool : Address) : blend_backstop_draw_audit.PoolBalance :=
  ⟨(env.poolBalance pool).1, (env.poolBalance pool).2.1, (env.poolBalance pool).2.2⟩

private theorem read_current_balance (env : State) (pool : Address) :
    storage.get_pool_balance env pool = ok (currentBalance env pool) := by
  rcases h : env.poolBalance pool with ⟨shares, tokens, q4w⟩
  simp [storage.get_pool_balance, blend_draw_ports.get_balance, bind_ok, currentBalance, h]

private theorem withdraw_deltas (before after : blend_backstop_draw_audit.PoolBalance)
    (env : State) (amount : I128) (success : before.withdraw env amount 0#i128 = ok after) :
    after.tokens.val = before.tokens.val - amount.val ∧
      after.shares.val = before.shares.val ∧ after.q4w.val = before.q4w.val := by
  unfold blend_backstop_draw_audit.PoolBalance.withdraw at success
  obtain ⟨_, _, tail⟩ := bind_eq_ok success
  obtain ⟨_, _, tail⟩ := bind_eq_ok tail
  obtain ⟨_, _, tail⟩ := bind_eq_ok tail
  obtain ⟨_, tokens, tail⟩ := bind_eq_ok tail
  obtain ⟨_, shares, tail⟩ := bind_eq_ok tail
  obtain ⟨_, queued, result⟩ := bind_eq_ok tail
  simp only [ok.injEq] at result
  rw [← result]
  exact ⟨i128_sub_eq_ok tokens, by simpa using i128_sub_eq_ok shares,
    by simpa using i128_sub_eq_ok queued⟩

/-- A successful draw commits the matching pool debit and LP transfer for a distinct recipient. -/
theorem draw_commits_readable_debit (before after : State) (pool recipient : Address) (amount : I128)
    (distinct : before.backstop ≠ recipient) (success : draw before pool amount recipient = ok after) :
    (after.poolBalance pool).2.1.val = (before.poolBalance pool).2.1.val - amount.val ∧
    (after.poolBalance pool).1.val = (before.poolBalance pool).1.val ∧
    (after.poolBalance pool).2.2.val = (before.poolBalance pool).2.2.val ∧
    (∀ other, other ≠ pool → after.poolBalance other = before.poolBalance other) ∧
    after.tokenBalance before.lpToken before.backstop =
      before.tokenBalance before.lpToken before.backstop - amount.val ∧
    after.tokenBalance before.lpToken recipient =
      before.tokenBalance before.lpToken recipient + amount.val ∧
    after.events = before.events ++ [(pool, recipient, amount)] ∧
    amount.val ≤ before.tokenBalance before.lpToken before.backstop := by
  unfold draw at success
  by_cases auth : before.authorized pool = true
  · simp [blend_draw_ports.extend_instance, blend_draw_ports.require_auth, auth, bind_ok] at success
    obtain ⟨mid, ran, emitted⟩ := bind_eq_ok success
    simp only [blend_draw_ports.emit_draw, ok.injEq] at emitted
    rw [← emitted]
    unfold execute_draw at ran
    obtain ⟨_, _, core⟩ := bind_eq_ok ran
    simp only [read_current_balance, bind_ok] at core
    obtain ⟨debited, withdrew, written⟩ := bind_eq_ok core
    obtain ⟨tokens, shares, queued⟩ := withdraw_deltas _ _ _ _ withdrew
    by_cases writable : before.writable pool = true
    · by_cases sufficient : 0 ≤ amount.val ∧ amount.val ≤ before.tokenBalance before.lpToken before.backstop
      · by_cases recipientFits : before.tokenBalance before.lpToken recipient + amount.val ≤ I128.max
        · simp [storage.set_pool_balance, blend_draw_ports.set_balance, writable,
            blend_draw_ports.get_backstop_token, blend_draw_ports.current_contract_address,
            blend_draw_ports.transfer, sufficient, distinct, recipientFits, bind_ok] at written
          rw [← written]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, sufficient.2⟩
          · simpa [currentBalance] using tokens
          · simpa [currentBalance] using shares
          · simpa [currentBalance] using queued
          · intro other different
            simp [different]
          · simp [distinct]
          · simp
        · simp [storage.set_pool_balance, blend_draw_ports.set_balance, writable,
            blend_draw_ports.get_backstop_token, blend_draw_ports.current_contract_address,
            blend_draw_ports.transfer, sufficient, distinct, recipientFits, bind_ok] at written
      · simp [storage.set_pool_balance, blend_draw_ports.set_balance, writable,
          blend_draw_ports.get_backstop_token, blend_draw_ports.current_contract_address,
          blend_draw_ports.transfer, sufficient, bind_ok] at written
    · simp [storage.set_pool_balance, blend_draw_ports.set_balance, writable, bind_fail] at written
  · simp [blend_draw_ports.extend_instance, blend_draw_ports.require_auth, auth, bind_ok, bind_fail] at success

/-- Commit the projected state only after the call completes successfully. -/
def committed (before : State) (pool recipient : Address) (amount : I128) : State :=
  match (draw before pool amount recipient).match with
  | .ok after => after
  | _ => before

/-- A transfer shortfall cannot commit the earlier storage write. -/
theorem draw_shortfall_keeps_prestate (before : State) (pool recipient : Address) (amount : I128)
    (distinct : before.backstop ≠ recipient)
    (shortfall : before.tokenBalance before.lpToken before.backstop < amount.val) :
    committed before pool recipient amount = before := by
  unfold committed
  cases h : draw before pool amount recipient using Result.cases
  case ret after =>
    have bounds := (draw_commits_readable_debit before after pool recipient amount distinct h).2.2.2.2.2.2.2
    omega
  all_goals simp only [Result.match.vis, Result.match.div]

#assert_module_standard_axioms

end BlendBackstopDrawProof
