import Mathlib

set_option autoImplicit false

namespace Audit.A3140s20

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
    C₀.p = 3 ∧
    C₀.length = 20 ∧
    C₀.dimension = 4 ∧
    C₀.minDistance = 12 ∧
    C.p = 3 ∧
    C.length = 10 ∧
    C.dimension = 4 ∧
    C.minDistance = 6 ∧
    C.weightEnumerator = [(0, 1), (6, 60), (9, 20)] ∧
    PuncturedParameters 3 C₀ C ∧
    OptimalDueToGriesmer C

end Audit.A3140s20
