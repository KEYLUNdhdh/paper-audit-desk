import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s30

noncomputable def phi (k i : ℕ) (c : ℝ) : ℝ :=
  ((Nat.choose k (i + 1) : ℝ) * (i : ℝ) ^ (i + 1) *
    (c * ((k : ℝ) - 1) - (i : ℝ) - 1) ^ (k - i - 1)) /
    (c * ((k : ℝ) - 1)) ^ k

def claim_1 : Prop :=
  ∀ k i : ℕ, 1 ≤ i ∧ i + 1 ≤ k →
    ∀ c₁ c₂ : ℝ, k / (k - 1) < c₁ ∧ c₁ < c₂ →
      phi k i c₂ ≤ phi k i c₁

end Audit.A3526s30
