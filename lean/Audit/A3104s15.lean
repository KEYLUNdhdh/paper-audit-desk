import Mathlib

set_option autoImplicit false

namespace Audit.A3104s15

def PrimePower (q : Nat) : Prop :=
  ∃ p r, Nat.Prime p ∧ r ≥ 1 ∧ q = p ^ r

structure ClassicalCode where
  fieldSize : Nat
  length : Nat
  dimension : Nat
  distance : Nat
  isGRS : Bool
  hermitianDualContaining : Bool

structure EAQECC where
  fieldSize : Nat
  length : Nat
  dimension : Nat
  distance : Nat
  entanglement : Nat

structure CSSCode where
  fieldSize : Nat
  length : Nat
  dimension : Nat
  distance : Nat

def IsClassicalCode (q n k d : Nat) : Prop :=
  ∃ C : ClassicalCode,
    C.fieldSize = q ∧
    C.length = n ∧
    C.dimension = k ∧
    C.distance = d

def IsHermitianDualContaining (q n k d : Nat) : Prop :=
  ∃ C : ClassicalCode,
    C.fieldSize = q ∧
    C.length = n ∧
    C.dimension = k ∧
    C.distance = d ∧
    C.hermitianDualContaining = true

def IsEAQECC (q n k d c : Nat) : Prop :=
  ∃ E : EAQECC,
    E.fieldSize = q ∧
    E.length = n ∧
    E.dimension = k ∧
    E.distance = d ∧
    E.entanglement = c

def IsCSSCode (q n k d : Nat) : Prop :=
  ∃ Q : CSSCode,
    Q.fieldSize = q ∧
    Q.length = n ∧
    Q.dimension = k ∧
    Q.distance = d

def claim_1 : Prop :=
  ∀ q n k d : Nat,
    q > 2 ∧
    PrimePower q ∧
    1 ≤ k ∧
    k ≤ n ∧
    1 ≤ d ∧
    (
      (∃ Q : CSSCode,
          Q.fieldSize = q ∧
          Q.length = n ∧
          Q.dimension = 2 * k - n ∧
          Q.distance = d) ↔
      IsHermitianDualContaining (q ^ 2) n k d
    ) ∧
    (
      (∃ Q : CSSCode,
          Q.fieldSize = q ∧
          Q.length = n ∧
          Q.dimension = 2 * k - n ∧
          Q.distance = d) →
      (
        (∀ c : Nat, 0 ≤ c → c ≤ n - k →
          ∃ d' : Nat, d' ≥ d ∧ IsEAQECC q (n + c) (2 * k - n) d' c) ∧
        (∀ c : Nat, 1 ≤ c → c ≤ n - k + 1 →
          ∃ d' : Nat, d' ≥ d ∧ IsEAQECC q (n + 1) (2 * k - n - 1 + c) d' c)
      )
    )

end Audit.A3104s15
