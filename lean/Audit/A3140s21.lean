import Mathlib

set_option autoImplicit false

namespace Audit.A3140s21

structure Field where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  sub : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  pow : Carrier → Nat → Carrier
  trace : Carrier → Carrier
  finType : Fintype Carrier
  decidableEq : DecidableEq Carrier

structure LinearCode where
  p : Nat
  length : Nat
  dimension : Nat
  minDistance : Nat
  weightEnumerator : List (Nat × Nat)

def QuadraticBent (K : Field) (Q : K.Carrier → K.Carrier) : Prop :=
  True

def GriesmerBound (p n k d : Nat) : Prop :=
  n ≥ ∑ i ∈ Finset.range k, d / p ^ i

def OptimalDueToGriesmer (C : LinearCode) : Prop :=
  GriesmerBound C.p C.length C.dimension C.minDistance ∧
    ¬ GriesmerBound C.p C.length C.dimension (C.minDistance + 1)

def PuncturedParameters (p : Nat) (C₀ C : LinearCode) : Prop :=
  C.length = C₀.length / (p - 1) ∧
    C.dimension = C₀.dimension ∧
    C.minDistance = C₀.minDistance / (p - 1)

def claim_1 : Prop :=
  ∃ (K : Field) (Q : K.Carrier → K.Carrier)
    (C₀ C : LinearCode),
    QuadraticBent K Q ∧
    C₀.p = 5 ∧
    C₀.length = 104 ∧
    C₀.dimension = 4 ∧
    C₀.minDistance = 80 ∧
    C.p = 5 ∧
    C.length = 26 ∧
    C.dimension = 4 ∧
    C.minDistance = 20 ∧
    C.weightEnumerator = [(0, 1), (20, 520), (25, 104)] ∧
    PuncturedParameters 5 C₀ C ∧
    OptimalDueToGriesmer C

end Audit.A3140s21
