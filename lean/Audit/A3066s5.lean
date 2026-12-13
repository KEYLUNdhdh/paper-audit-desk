import Mathlib

set_option autoImplicit false

namespace Audit.A3066s5

def Classifier := ℝ → ℝ

def FalsePositive (h : Classifier) : ℝ := 0

def FalseNegative (h : Classifier) : ℝ := 0

def Cost (a b : ℝ) (h : Classifier) : ℝ :=
  a * FalsePositive h + b * FalseNegative h

def ConstantClassifier (c : ℝ) : Classifier := fun _ => c

def claim_1 : Prop :=
  ∀ (a b : ℝ) (mu : ℝ) (calibrated : Classifier → Prop)
      (falsePositive falseNegative : Classifier → ℝ),
    0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) →
      calibrated (ConstantClassifier mu) ∧
      ∀ h : Classifier, calibrated h →
        a * falsePositive h + b * falseNegative h ≤
          a * falsePositive (ConstantClassifier mu) +
            b * falseNegative (ConstantClassifier mu)

end Audit.A3066s5
