import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s7

def Classifier := ℝ → ℝ

def CostFunction := ℕ → Classifier → ℝ

def claim_1 : Prop :=
  ∀ (t : ℕ)
    (h h' : Classifier)
    (calibration : Classifier → ℝ)
    (falsePositiveRate falseNegativeRate : ℕ → Classifier → ℝ)
    (cost : CostFunction)
    (μ δCal : ℝ),
    μ ≠ 0 →
    μ ≠ 1 →
    calibration h = δCal →
    h' ≠ h →
    (falsePositiveRate t h' <
        falsePositiveRate t h - 4 * δCal / (1 - μ) ∨
      falseNegativeRate t h' <
        falseNegativeRate t h - 4 * δCal / μ) →
    cost t h' < cost t h ∨ calibration h > δCal

end Audit.A3066s7
