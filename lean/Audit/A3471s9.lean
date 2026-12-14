import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s9

noncomputable def indRob {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (eps t : ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ := by
  classical
  exact if ∃ x' : EuclideanSpace ℝ (Fin d), ‖x' - p.1‖ ≤ eps ∧ p.2 * (∑ i, w i * x' i) ≤ t then 1 else 0

noncomputable def robErr {d : ℕ} (D : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (w : EuclideanSpace ℝ (Fin d)) (eps : ℝ) : ℝ :=
  ∫ p, indRob w eps 0 p ∂D

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d n : ℕ) (b eps delta : ℝ),
      0 < n →
      0 < delta →
      ∀ (D : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ)),
        MeasureTheory.IsProbabilityMeasure D →
        (∀ᶠ p : EuclideanSpace ℝ (Fin d) × ℝ in MeasureTheory.ae D, ‖p.1‖ ≤ b) →
          ENNReal.ofReal (1 - delta) ≤
            MeasureTheory.Measure.pi (fun _ : Fin n => D)
              {s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
                ∀ (gamma : ℝ) (w : EuclideanSpace ℝ (Fin d)),
                  0 < gamma → ‖w‖ = 1 →
                  robErr D w eps ≤
                    (∑ i, indRob w eps (2 * gamma) (s i)) / (n : ℝ) +
                      Real.sqrt ((C / (n : ℝ)) * ((b ^ 2 / gamma ^ 2) * Real.log (n : ℝ) + Real.log (1 / delta)))}

end Audit.A3471s9
