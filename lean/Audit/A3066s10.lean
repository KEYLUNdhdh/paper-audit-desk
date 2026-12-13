import Mathlib

set_option autoImplicit false

namespace Audit.A3066s10

def Classifier := Real → Real
def Cost := Classifier → Real

def calibrationGap (h : Classifier) : Real := 0

def cfp (h : Classifier) : Real := 0

def cfn (h : Classifier) : Real := 0

def algorithmOutput (h1 h2 : Classifier) (g1 g2 : Cost) : Prop :=
  calibrationGap h1 = 0 ∧ calibrationGap h2 = 0 ∧ g1 h1 = g2 h2

def lowestPossible (h1 h2 : Classifier) (g1 g2 : Cost) : Prop :=
  ∀ (q1 q2 : Classifier),
    calibrationGap q1 = 0 →
    calibrationGap q2 = 0 →
    g1 q1 = g2 q2 →
    cfp q1 ≥ cfp h1 ∧ cfn q1 ≥ cfn h2

def claim_1 : Prop :=
  ∀ (h1 h2 : Classifier) (g1 g2 : Cost),
    algorithmOutput h1 h2 g1 g2 →
    lowestPossible h1 h2 g1 g2

end Audit.A3066s10
