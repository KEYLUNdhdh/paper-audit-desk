import Mathlib

set_option autoImplicit false

namespace Audit.A3066s2

def Classifier := Real → Real

def calibrationGap (h : Classifier) : Real := 0

def cfp (h : Classifier) : Real := 0

def cfn (h : Classifier) : Real := 0

def claim_1 : Prop :=
  ∀ (h : Classifier) (δcal : Real) (μ : Real),
    calibrationGap h ≤ δcal →
    |μ * cfn h - (1 - μ) * cfp h| ≤ 2 * δcal

end Audit.A3066s2
