import Mathlib

set_option autoImplicit false

namespace Audit.A3066s4

def Classifier := Real → Real

def calibrationGap (h : Classifier) : Real := 0

def cfp (h : Classifier) : Real := 0

def cfn (h : Classifier) : Real := 0

def claim_1 : Prop :=
  ∀ (h : Classifier) (μ : Real),
    calibrationGap h = 0 →
    0 < μ →
    cfn h = ((1 - μ) / μ) * cfp h

end Audit.A3066s4
