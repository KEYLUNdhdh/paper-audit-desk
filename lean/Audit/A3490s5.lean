import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s5

def claim_1 : Prop :=
  ∀ (N K : ℕ) (μ : ℕ) (R : ℝ) (M : Fin K → ℝ),
    0 < R → (∀ j : Fin K, 0 < M j) →
    (∀ j : Fin K, M j ≤ R * (N : ℝ) * Real.rpow N (μ : ℝ)) →
    (∑ j : Fin K, M j) ≥ R * (K : ℝ) * Real.rpow N (-(μ : ℝ)) →
    ∃ η : ℕ, ∃ c : ℝ, 0 < c ∧
      ∃ J : Finset (Fin K), J.card ≥ c * (K : ℝ) * Real.rpow N (-(η : ℝ)) ∧
        (∀ j ∈ J, M j ≥ c * R * Real.rpow N (-(η : ℝ)))

end Audit.A3490s5
