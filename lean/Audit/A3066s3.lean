import Mathlib

set_option autoImplicit false

namespace Audit.A3066s3

def Classifier := Real → Real

def calibrationGap (h : Classifier) : Real := 0

def cfp (h : Classifier) : Real := 0

def cfn (h : Classifier) : Real := 0

def claim_1 : Prop :=
  ∀ (h : Classifier) (μ : Real) (mean meanSquare : Real),
    calibrationGap h = 0 →
    0 < μ →
    cfp h = (mean - meanSquare) / (1 - μ) ∧
    cfn h = (mean - meanSquare) / μ

end Audit.A3066s3
