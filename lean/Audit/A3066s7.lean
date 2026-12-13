import Mathlib

set_option autoImplicit false

namespace Audit.A3066s7

def Classifier := Real → Real
def Cost := Classifier → Real

def calibrationGap (h : Classifier) : Real := 0

def cfp (h : Classifier) : Real := 0

def cfn (h : Classifier) : Real := 0

def claim_1 : Prop :=
  ∀ (h h' : Fin 2 → Classifier) (g : Fin 2 → Cost)
    (δcal : Real) (μ : Fin 2 → Real),
    (∀ t, calibrationGap (h t) = δcal) →
    (∀ t, 0 < μ t) →
    ∀ t : Fin 2,
      (cfp (h' t) < cfp (h t) - 4 * δcal / (1 - μ t) ∨
        cfn (h' t) < cfn (h t) - 4 * δcal / μ t) →
      g t (h' t) < g t (h t) ∨ calibrationGap (h t) > δcal

end Audit.A3066s7
