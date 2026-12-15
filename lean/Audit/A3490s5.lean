import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s5

def claim_1 : Prop :=
  ∀ (μ N R : ℝ) (K : ℕ) (M : Fin K → ℝ),
    0 ≤ μ ∧ 0 < N ∧ 0 < R ∧
    (∀ j, 0 < M j) ∧
    (∀ j, M j ≤ R * N ^ μ) ∧
    (∑ j, M j) ≥ R * (K : ℝ) * N ^ (-μ) →
    ∃ C c₁ c₂ : ℝ,
      0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∃ J : Finset (Fin K),
        (J.card : ℝ) ≥ c₁ * N ^ (-C * μ) * (K : ℝ) ∧
        ∀ j ∈ J, M j ≥ c₂ * N ^ (-C * μ) * R

end Audit.A3490s5
