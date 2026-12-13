import Mathlib

set_option autoImplicit false

namespace Audit.A3104s29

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

def IsClassicalCode (q n k d : Nat) : Prop :=
  ∃ C : ClassicalCode,
    C.fieldSize = q ∧
    C.length = n ∧
    C.dimension = k ∧
    C.distance = d

def IsHermitianDualContainingGRS (q n k d : Nat) : Prop :=
  ∃ C : ClassicalCode,
    C.fieldSize = q ∧
    C.length = n ∧
    C.dimension = k ∧
    C.distance = d ∧
    C.isGRS = true ∧
    C.hermitianDualContaining = true

def IsEAQECC (q n k d c : Nat) : Prop :=
  ∃ E : EAQECC,
    E.fieldSize = q ∧
    E.length = n ∧
    E.dimension = k ∧
    E.distance = d ∧
    E.entanglement = c

def HasHermitianHullDimension (q n k hullDimension : Nat) : Prop :=
  ∃ C : ClassicalCode,
    C.fieldSize = q ∧
    C.length = n ∧
    C.dimension = k ∧
    C.distance = n - k + 1 ∧
    C.hermitianDualContaining = true

def FirstTableFamily (q n k : Nat) (r m : Nat) : Prop :=
  (r * m ≤ n ∧
   n ≤ r * m + 1 ∧
   1 ≤ k ∧
   (k : ℚ) ≤ (m - 1 : ℚ) / (q + 1 : ℚ) ∧
   m ∣ q ^ 2 - 1 ∧
   r ≤ (q ^ 2 - 1) / m)

def ThirdTableFamily (q n k : Nat) (a m : Nat) : Prop :=
  q = 2 * a * m + 1 ∧
  ((q ^ 2 - 1 : ℚ) / (a : ℚ) = n) ∧
  (n - (a + 1) * m ≤ k ∧
   k ≤ n - 1)

def FourthTableFamily (q n k : Nat) (a m : Nat) : Prop :=
  q = 2 * a * m - 1 ∧
  ((q ^ 2 - 1 : ℚ) / (2 * a : ℚ) - q + 1 = n) ∧
  (n - (a + 1) * m + 3 ≤ k ∧
   k ≤ n - 1)

def TableConclusion (q n k : Nat) : Prop :=
  IsHermitianDualContainingGRS (q ^ 2) n k (n - k + 1) ∧
  HasHermitianHullDimension (q ^ 2) (n + 1) k (n - k) ∧
  IsEAQECC q (n + 1) (2 * k - n) (n - k + 2) 1 ∧
  IsEAQECC q (n + 1) 1 (k + 1) (2 * k - n - 1)

def claim_1 : Prop :=
  ∀ q n k : Nat,
    q > 2 ∧
    PrimePower q ∧
    (
      (∀ r m : Nat, FirstTableFamily q n k r m → TableConclusion q n k) ∧
      (∀ a m : Nat, ThirdTableFamily q n k a m → TableConclusion q n k) ∧
      (∀ a m : Nat, FourthTableFamily q n k a m → TableConclusion q n k)
    )

end Audit.A3104s29
