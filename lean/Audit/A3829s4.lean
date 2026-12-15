import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s4

def Policy := ℕ → ℕ → ℝ

def QFunction := ℕ → ℕ → ℝ

structure RLModel where
  discount : ℝ
  discount_pos : 0 < discount
  discount_lt_one : discount < 1
  reward : ℕ → ℕ → ℝ
  rewardBound : ℝ
  reward_bound : ∀ s a, |reward s a| ≤ rewardBound
  behavior : Policy
  exactIterate : ℕ → Policy → QFunction → Prop
  nuCQLIterate : ℕ → ℝ → Policy → Policy → Policy → QFunction → Prop
  value : QFunction → Policy → ℕ → ℝ

def claim_1 : Prop :=
  ∀ (M : RLModel) (π : Policy) (α : ℝ) (k : ℕ) (ν : Policy),
    0 < α →
    0 < k →
    ((∀ (qhat q : QFunction) (s : ℕ),
        M.nuCQLIterate k α π ν M.behavior qhat →
        M.exactIterate k π q →
        M.value qhat π s ≤ M.value q π s) → ν = M.behavior)

end Audit.A3829s4
