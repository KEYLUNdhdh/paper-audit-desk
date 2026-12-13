import Mathlib

set_option autoImplicit false

namespace Audit.A3066s8

def Classifier := ℝ → ℝ

def FalsePositive (h : Classifier) : ℝ := 0

def FalseNegative (h : Classifier) : ℝ := 0

def Cost (a b : ℝ) (h : Classifier) : ℝ :=
  a * FalsePositive h + b * FalseNegative h

def claim_1 : Prop :=
  ∀ (a b : ℝ) (ht htPrime : Classifier)
      (perfectlyCalibrated : Classifier → Prop)
      (falsePositive falseNegative : Classifier → ℝ),
    0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) →
      perfectlyCalibrated ht ∧ perfectlyCalibrated htPrime →
        a * falsePositive ht + b * falseNegative ht ≤
            a * falsePositive htPrime + b * falseNegative htPrime →
          falsePositive ht ≤ falsePositive htPrime ∧
          falseNegative ht ≤ falseNegative htPrime ∧
          ((falsePositive ht = falsePositive htPrime ∨
              falseNegative ht = falseNegative htPrime) →
            a * falsePositive ht + b * falseNegative ht =
              a * falsePositive htPrime + b * falseNegative htPrime)

end Audit.A3066s8
