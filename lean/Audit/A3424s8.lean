import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s8

def PrimePower (q : Nat) : Prop :=
  ∃ p r : Nat, Nat.Prime p ∧ q = p ^ r

structure BCHCode (q m : Nat) where
  dimension : Nat
  minimumDistance : Nat

def delta2 (q m : Nat) : Nat :=
  (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)

def claim_1 : Prop :=
  ∀ q m : Nat, PrimePower q → 1 < m →
    let n : Nat := q ^ m - 1
    let δ₂ : Nat := delta2 q m
    ∀ c : BCHCode q m,
      c.dimension = (if Odd m then 2 * m + 1 else 3 * m / 2 + 1) ∧
      c.minimumDistance ≥ δ₂ ∧
      (Nat.Prime q → c.minimumDistance = δ₂)

end Audit.A3424s8
