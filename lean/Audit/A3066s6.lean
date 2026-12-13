import Mathlib

set_option autoImplicit false

namespace Audit.A3066s6

def Classifier := ℝ → ℝ

def FalsePositive (h : Classifier) : ℝ := 0

def FalseNegative (h : Classifier) : ℝ := 0

def Cost (a b : ℝ) (h : Classifier) : ℝ :=
  a * FalsePositive h + b * FalseNegative h

def ConstantClassifier (c : ℝ) : Classifier := fun _ => c

def DerivedByInterpolation (h2 hTrivial hInterpolated : Classifier)
    (alpha : ℝ) : Prop :=
  ∀ x : ℝ,
    hInterpolated x = (1 - alpha) * h2 x + alpha * hTrivial x

def claim_1 : Prop :=
  ∀ (a b : ℝ) (alpha : ℝ) (h2 hTrivial hInterpolated : Classifier)
      (falsePositive falseNegative : Classifier → ℝ),
    0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ alpha ∧ alpha ≤ 1 →
      DerivedByInterpolation h2 hTrivial hInterpolated alpha →
        a * falsePositive hInterpolated + b * falseNegative hInterpolated =
          (1 - alpha) * (a * falsePositive h2 + b * falseNegative h2) +
            alpha * (a * falsePositive hTrivial + b * falseNegative hTrivial)

end Audit.A3066s6
