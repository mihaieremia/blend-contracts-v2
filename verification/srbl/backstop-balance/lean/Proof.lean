import BackstopBalance
import SorobanLean.ProofAudit
import SorobanLeanAeneas.ResultLemmas

open Aeneas Aeneas.Std Result blend_backstop_balance_audit
open SorobanLeanAeneas.ResultLemmas

namespace BlendBackstopBalance

theorem deposit_delta (before after : PoolBalance) (tokens shares : I128)
    (success : before.deposit tokens shares = ok after) :
    after.tokens.val = before.tokens.val + tokens.val ∧
    after.shares.val = before.shares.val + shares.val ∧ after.q4w = before.q4w := by
  unfold PoolBalance.deposit at success
  obtain ⟨newTokens, hTokens, tail⟩ := bind_eq_ok success
  obtain ⟨newShares, hShares, result⟩ := bind_eq_ok tail
  simp only [ok.injEq] at result
  rw [← result]
  exact ⟨i128_add_eq_ok hTokens, i128_add_eq_ok hShares, rfl⟩

theorem withdraw_delta (before after : PoolBalance) (env : soroban_sdk_aeneas_shim.Env)
    (tokens shares : I128) (success : before.withdraw env tokens shares = ok after) :
    after.tokens.val = before.tokens.val - tokens.val ∧
    after.shares.val = before.shares.val - shares.val ∧
    after.q4w.val = before.q4w.val - shares.val := by
  unfold PoolBalance.withdraw at success
  obtain ⟨_, _, tail⟩ := bind_eq_ok success
  obtain ⟨_, _, tail⟩ := bind_eq_ok tail
  obtain ⟨_, _, tail⟩ := bind_eq_ok tail
  obtain ⟨_, hTokens, tail⟩ := bind_eq_ok tail
  obtain ⟨_, hShares, tail⟩ := bind_eq_ok tail
  obtain ⟨_, hQueued, result⟩ := bind_eq_ok tail
  simp only [ok.injEq] at result
  rw [← result]
  exact ⟨i128_sub_eq_ok hTokens, i128_sub_eq_ok hShares, i128_sub_eq_ok hQueued⟩

theorem withdrawal_requires_covered_amounts (before after : PoolBalance)
    (env : soroban_sdk_aeneas_shim.Env) (tokens shares : I128)
    (success : before.withdraw env tokens shares = ok after) :
    tokens ≤ before.tokens ∧ shares ≤ before.shares ∧ shares ≤ before.q4w := by
  unfold PoolBalance.withdraw at success
  obtain ⟨unit, hTokens, tail⟩ := bind_eq_ok success
  obtain ⟨unit', hShares, tail⟩ := bind_eq_ok tail
  obtain ⟨unit'', hQueued, _⟩ := bind_eq_ok tail
  cases unit
  cases unit'
  cases unit''
  exact ⟨le_of_not_gt (massert_eq_ok hTokens), le_of_not_gt (massert_eq_ok hShares),
    le_of_not_gt (massert_eq_ok hQueued)⟩

theorem queue_delta (before after : PoolBalance) (shares : I128)
    (success : before.queue_for_withdraw shares = ok after) :
    after.q4w.val = before.q4w.val + shares.val ∧
    after.tokens = before.tokens ∧ after.shares = before.shares := by
  unfold PoolBalance.queue_for_withdraw at success
  obtain ⟨_, hQueued, result⟩ := bind_eq_ok success
  simp only [ok.injEq] at result
  rw [← result]
  exact ⟨i128_add_eq_ok hQueued, rfl, rfl⟩

theorem dequeue_delta (before after : PoolBalance) (env : soroban_sdk_aeneas_shim.Env)
    (shares : I128) (success : before.dequeue_q4w env shares = ok after) :
    after.q4w.val = before.q4w.val - shares.val ∧
    after.tokens = before.tokens ∧ after.shares = before.shares := by
  unfold PoolBalance.dequeue_q4w at success
  obtain ⟨_, _, tail⟩ := bind_eq_ok success
  obtain ⟨_, hQueued, result⟩ := bind_eq_ok tail
  simp only [ok.injEq] at result
  rw [← result]
  exact ⟨i128_sub_eq_ok hQueued, rfl, rfl⟩

/-- The queued-share remainder is conserved when burning the same shares from both totals. -/
theorem withdrawal_preserves_unqueued_shares (before after : PoolBalance)
    (env : soroban_sdk_aeneas_shim.Env) (tokens shares : I128)
    (success : before.withdraw env tokens shares = ok after) :
    after.shares.val - after.q4w.val = before.shares.val - before.q4w.val := by
  obtain ⟨_, hShares, hQueued⟩ := withdraw_delta before after env tokens shares success
  omega

/-- Chaining an equal deposit, queue, and withdrawal restores the three local balances. -/
theorem deposit_queue_withdraw_reconciles (initial deposited queued final : PoolBalance)
    (env : soroban_sdk_aeneas_shim.Env) (tokens shares : I128)
    (hDeposit : initial.deposit tokens shares = ok deposited)
    (hQueue : deposited.queue_for_withdraw shares = ok queued)
    (hWithdraw : queued.withdraw env tokens shares = ok final) :
    final.tokens.val = initial.tokens.val ∧ final.shares.val = initial.shares.val ∧
      final.q4w.val = initial.q4w.val := by
  obtain ⟨hDT, hDS, hDQ⟩ := deposit_delta initial deposited tokens shares hDeposit
  obtain ⟨hQQ, hQT, hQS⟩ := queue_delta deposited queued shares hQueue
  obtain ⟨hWT, hWS, hWQ⟩ := withdraw_delta queued final env tokens shares hWithdraw
  rw [hQT] at hWT
  rw [hQS] at hWS
  rw [hDQ] at hQQ
  omega

#assert_module_standard_axioms

end BlendBackstopBalance
