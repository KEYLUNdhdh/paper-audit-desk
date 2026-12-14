import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s29

def claim_1 : Prop :=
  ∀ a b : ℝ, ∀ k₁ k₂ : ℕ, 0 < a → 0 < b → (k₁ : ℝ) < a → (k₂ : ℝ) < b →
    (∏ i ∈ Finset.Icc 1 k₁, (a - (i : ℝ))) * (∏ i ∈ Finset.Icc 1 k₂, (b - (i : ℝ))) / (∏ i ∈ Finset.Icc 1 (k₁ + k₂), (a + b - (i : ℝ)))
      = (a ^ k₁ * b ^ k₂ / (a + b) ^ (k₁ + k₂)) * ((∏ i ∈ Finset.Icc 1 k₁, (a + b - (a + b) / a * (i : ℝ))) * (∏ i ∈ Finset.Icc 1 k₂, (a + b - (a + b) / b * (i : ℝ))) / (∏ i ∈ Finset.Icc 1 (k₁ + k₂), (a + b - (i : ℝ))))
    ∧ (∏ i ∈ Finset.Icc 1 k₁, (a - (i : ℝ))) * (∏ i ∈ Finset.Icc 1 k₂, (b - (i : ℝ))) / (∏ i ∈ Finset.Icc 1 (k₁ + k₂), (a + b - (i : ℝ))) ≤ a ^ k₁ * b ^ k₂ / (a + b) ^ (k₁ + k₂)

end Audit.A3526s29
