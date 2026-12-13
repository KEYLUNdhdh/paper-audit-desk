import Mathlib

set_option autoImplicit false

namespace Audit.A3066s11

def Classifier := Real → Real
def Cost := Classifier → Real

def calibrationGap (h : Classifier) : Real := 0

def cfp (h : Classifier) : Real := 0

def cfn (h : Classifier) : Real := 0

def commonDenominator (D : Nat) (A : Fin 4 → Fin 4 → ℚ) : Prop :=
  ∀ i j, ∃ k : Int, (D : ℚ) * A i j = k

def upperBounded (M : Nat) (A : Fin 4 → Fin 4 → ℚ) : Prop :=
  ∀ i j, A i j ≤ (M : ℚ)

def claim_1 : Prop :=
  ∀ (h : Fin 2 → Classifier) (g g' : Fin 2 → Cost)
    (δcal δcost : Real) (A : Fin 4 → Fin 4 → ℚ) (D M : Nat),
    (∀ t, calibrationGap (h t) ≤ δcal) →
    (∀ t, |g t (h t) - g' t (h t)| ≤ δcost) →
    g 0 ≠ g 1 →
    commonDenominator D A →
    upperBounded M A →
    ∃ L : Real,
      ∀ t : Fin 2,
        cfp (h t) ≤ L * max (2 * δcal / (1 - (0 : Real)))
          (max (2 * δcal / (1 - (1 : Real))) δcost) ∧
        cfn (h t) ≤ L * max (2 * δcal / (1 - (0 : Real)))
          (max (2 * δcal / (1 - (1 : Real))) δcost)

end Audit.A3066s11
