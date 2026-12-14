import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s19

noncomputable def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (n : ℕ)
    (a : ℕ → ℕ → Ω → ℝ) (σ : ℝ),
    (∀ (i j : ℕ) (ω : Ω), a i j ω = 0 ∨ a i j ω = 1) →
    ∀ (i j : ℕ), 1 ≤ i → i < j → j ≤ n →
      (∫ ω, a i j ω ∂P) = 1 / 2 ∧
      ProbabilityTheory.variance (fun ω => (a i j ω) ^ 2) P = 1 / 4 ∧
      (1 / 4 : ℝ) = σ ^ 2 ∧
      ∀ k : ℕ, 1 ≤ k → (∫ ω, (a i j ω) ^ (2 * k) ∂P) = (1 / 4) ^ k

end Audit.A3672s19
