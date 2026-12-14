import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s12

def PrimePower (q : Nat) : Prop :=
  ∃ p r : Nat, Nat.Prime p ∧ q = p ^ r

structure BCHCode (q m : Nat) where
  dimension : Nat
  minimumDistance : Nat

def claim_1 : Prop :=
  ∀ q : Nat, PrimePower q → 2 < q →
    let δ : Nat := q ^ 3 - q ^ 2 - q - 2
    let n : Nat := q ^ 3 - 1
    2 ≤ δ ∧ δ < n ∧
    ∃ c₁ c₂ : BCHCode q 3,
      c₁.dimension = 7 ∧
      c₁.minimumDistance ≥ q ^ 3 - q ^ 2 - q - 1 ∧
      c₂.dimension = 8 ∧
      c₂.minimumDistance ≥ q ^ 3 - q ^ 2 - q - 2

end Audit.A3424s12
