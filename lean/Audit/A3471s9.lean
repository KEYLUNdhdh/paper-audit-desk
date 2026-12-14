import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s9

noncomputable def ind1 {α : Type*} (s : Set α) (a : α) : ℝ :=
  s.indicator (fun _ => (1 : ℝ)) a

def dotR {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, w i * x i

noncomputable def robustRisk {d : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × {y : ℝ // y = -1 ∨ y = 1}))
    (ε : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ p, ind1 {q | ∃ x' ∈ Metric.closedBall q.1 ε, (q.2 : ℝ) * dotR w x' ≤ 0} p ∂μ

def claim_1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (d n : ℕ) (ε b : ℝ), 0 < n → 0 ≤ ε → 0 ≤ b →
      ∀ (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × {y : ℝ // y = -1 ∨ y = 1})),
        μ Set.univ = 1 →
        (∀ᵐ p ∂μ, ‖p.1‖ ≤ b) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          1 - δ ≤
            (MeasureTheory.Measure.pi (fun _ : Fin n => μ)
              {s | ∀ γ : ℝ, 0 < γ →
                ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 →
                  robustRisk μ ε w ≤
                    (1 / (n : ℝ)) * ∑ i, ind1 {s | ∃ x' ∈ Metric.closedBall (s i).1 ε, ((s i).2 : ℝ) * dotR w x' ≤ 2 * γ} s +
                      Real.sqrt (C / (n : ℝ) * ((b ^ 2 / γ ^ 2) * Real.log (n : ℝ) + Real.log (1 / δ)))}).toReal

end Audit.A3471s9
