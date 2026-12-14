import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3464s1

def claim_1 : Prop :=
  ∀ {m n : Type*} [Fintype m] [Fintype n]
    (α : ℝ) (Q : m → n → ℝ) (W : m → n → ℝ),
    (∀ (Z : m → n → ℝ),
      α * ∑ j, Real.sqrt (∑ i, (W i j) ^ 2) +
        (1 / 2) * ∑ i, ∑ j, (W i j - Q i j) ^ 2 ≤
      α * ∑ j, Real.sqrt (∑ i, (Z i j) ^ 2) +
        (1 / 2) * ∑ i, ∑ j, (Z i j - Q i j) ^ 2) →
    ∀ (i₀ : n),
      (∑ i, (Q i i₀) ^ 2) > 0 →
      Real.sqrt (∑ i, (Q i i₀) ^ 2) > α →
      ∀ i, W i i₀ = (Real.sqrt (∑ j, (Q j i₀) ^ 2) - α) /
        Real.sqrt (∑ j, (Q j i₀) ^ 2) * Q i i₀ ∧
      (∀ i, Real.sqrt (∑ j, (Q j i₀) ^ 2) ≤ α → W i i₀ = 0)

end Audit.A3464s1
