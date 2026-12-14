import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s1

def Classifier := ℝ → ℝ

def CostFunction := ℕ → Classifier → ℝ

def PerfectlyCalibrated (calibration : Classifier → ℝ) (h : Classifier) : Prop :=
  calibration h = 0

def PerfectClassifier
    (falsePositiveRate falseNegativeRate : ℕ → Classifier → ℝ)
    (t : ℕ) (h : Classifier) : Prop :=
  falsePositiveRate t h = 0 ∧ falseNegativeRate t h = 0

def claim_1 : Prop :=
  ∀ (h₁ h₂ : Classifier)
    (calibration : Classifier → ℝ)
    (falsePositiveRate falseNegativeRate : ℕ → Classifier → ℝ)
    (cost cost' : CostFunction)
    (μ₁ μ₂ : ℝ),
    μ₁ ≠ μ₂ →
    PerfectlyCalibrated calibration h₁ →
    PerfectlyCalibrated calibration h₂ →
    cost ≠ cost' →
    cost 1 h₁ = cost 2 h₂ →
    cost' 1 h₁ = cost' 2 h₂ →
    PerfectClassifier falsePositiveRate falseNegativeRate 1 h₁ ∧
      PerfectClassifier falsePositiveRate falseNegativeRate 2 h₂

end Audit.A3066s1
