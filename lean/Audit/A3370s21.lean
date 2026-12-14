import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s21

def claim_1 : Prop :=
  ∀ (N n : ℕ) (M τ α αM γ : ℝ) (T : Finset (Fin N)),
    0 < M →
    0 < τ →
    τ < 1 →
    0 < α →
    α < 1 →
    αM ≤ α →
    (n : ℝ) ≠ 0 →
    γ ^ 2 = 2 * ((1 + Real.sqrt 5) / 2) ^ 2 / (1 - τ) →
    (T.card : ℝ) ≤ αM ^ 2 / γ ^ 2 * |τ * (N : ℝ)| / (n : ℝ) →
    αM ^ 2 / γ ^ 2 * |τ * (N : ℝ)| / (n : ℝ) < (T.card : ℝ) + 1 →
    ∀ (U : Type) [MeasurableSpace U] (μ : MeasureTheory.Measure U)
      [MeasureTheory.IsProbabilityMeasure μ]
      (Ωset : U → Finset (Fin N)) (P0 Q0 : U → Fin N → ℂ),
      let εM : ℝ := Real.sqrt (2 * M * Real.log (N : ℝ) / |τ * (N : ℝ)|)
      let BM : Set U := {ω | ((Ωset ω).card : ℝ) < (1 - εM) * |τ * (N : ℝ)|}
      let εn : ℝ := 2 * (1 - εM) ^ (-(2 * (n : ℤ))) * (n : ℝ) ^ 2 *
        Real.exp (-(n : ℝ)) * α ^ (2 * n) * (0.42 : ℝ) ^ (-(2 * (n : ℤ)))
      (∀ t : Fin N, ∃ At : Set U,
        1 - εn < (μ At).toReal ∧
        ∀ ω ∈ At ∩ BMᶜ, ‖P0 ω t‖ < 0.91 ∧ ‖Q0 ω t‖ < 0.91) ∧
      (μ {ω | ∃ t : Fin N, 0.91 < ‖P0 ω t‖}).toReal ≤
        (N : ℝ) ^ (-M) + (N : ℝ) * εn ∧
      (μ {ω | ∃ t : Fin N, 0.91 < ‖Q0 ω t‖}).toReal ≤
        (N : ℝ) ^ (-M) + (N : ℝ) * εn

end Audit.A3370s21
