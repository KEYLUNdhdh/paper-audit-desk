import Mathlib

set_option autoImplicit false

namespace Audit.A3140s8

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

def claim_1 : Prop :=
  ∃ (K : Field) (Q : K.Carrier → K.Carrier) (C : LinearCode),
    QuadraticBent K Q ∧
    (∀ x : K.Carrier,
      Q x = K.trace
        (K.sub (K.sub (K.pow x 10) (K.pow x 6)) (K.pow x 2))) ∧
    C.p = 3 ∧
    C.length = 80 ∧
    C.dimension = 5 ∧
    C.minDistance = 48 ∧
    C.weightEnumerator =
      [(0, 1), (48, 90), (54, 80), (60, 72)]

end Audit.A3140s8
