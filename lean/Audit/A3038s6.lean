import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3038s6

def NotComf (n : ℕ) (δ L0 : ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ u v : ℝ, (∃ i, x i = u) ∧ (∃ j, x j = v) ∧ L0 ≤ u ∧ u < v ∧
    (∀ w, (∃ k, x k = w) → ¬ (u < w ∧ w < v)) ∧ v - u < δ * Real.exp (-u)

def claim_1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 2 < L → ∀ n : ℕ, 0 < n →
    |L - (n : ℝ)| < L ^ ((3 : ℝ) / 4) → ∀ δ : ℝ, 0 < δ → ∀ L0 : ℝ,
    0 ≤ L0 → L0 < L →
    (MeasureTheory.volume
      {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) L) ∧ NotComf n δ L0 x}).toReal
      ≤ C * δ * Real.exp (-L0) * L ^ n

end Audit.A3038s6
