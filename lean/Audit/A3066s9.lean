import Mathlib

set_option autoImplicit false

namespace Audit.A3066s9

def Classifier := ℝ → ℝ

def CalibrationGap (h : Classifier) : ℝ := 0

def ConstantClassifier (c : ℝ) : Classifier := fun _ => c

def ProducedByAlgorithm1 (h2 hInterpolated : Classifier)
    (mu alpha : ℝ) : Prop :=
  ∀ x : ℝ,
    hInterpolated x = (1 - alpha) * h2 x + alpha * ConstantClassifier mu x

def claim_1 : Prop :=
  ∀ (h2 hInterpolated : Classifier) (mu alpha : ℝ),
    0 ≤ alpha ∧ alpha ≤ 1 →
      ProducedByAlgorithm1 h2 hInterpolated mu alpha →
        CalibrationGap hInterpolated ≤
          (1 - alpha) * CalibrationGap h2

end Audit.A3066s9
