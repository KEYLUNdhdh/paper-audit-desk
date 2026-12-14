import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s5

def PrimePower (q : Nat) : Prop :=
  ∃ p r : Nat, Nat.Prime p ∧ q = p ^ r

structure BCHCode (q m : Nat) where
  dimension : Nat
  minimumDistance : Nat
  weightDistribution : List (Nat × Nat)

def delta2 (q m : Nat) : Nat :=
  (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)

def table1 (m : Nat) : List (Nat × Nat) :=
  [(0, 1),
   (2 ^ (m - 1) - 2 ^ ((m - 1) / 2),
     (2 ^ m - 1) * (2 ^ ((m - 1) / 2) + 1) * 2 ^ ((m - 3) / 2)),
   (2 ^ (m - 1), (2 ^ m - 1) * (2 ^ (m - 1) + 1)),
   (2 ^ (m - 1) + 2 ^ ((m - 1) / 2),
     (2 ^ m - 1) * (2 ^ ((m - 1) / 2) - 1) * 2 ^ ((m - 3) / 2))]

def table2 (m : Nat) : List (Nat × Nat) :=
  [(0, 1),
   (2 ^ (m - 1) - 2 ^ ((m - 2) / 2),
     (2 ^ (m / 2) - 1) * (2 ^ (m - 1) + 2 ^ ((m - 2) / 2))),
   (2 ^ (m - 1), 2 ^ m - 1),
   (2 ^ (m - 1) + 2 ^ ((m - 2) / 2),
     (2 ^ (m / 2) - 1) * (2 ^ (m - 1) - 2 ^ ((m - 2) / 2)))]

def table3 (q m : Nat) : List (Nat × Nat) :=
  [(0, 1),
   ((q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2),
     (q - 1) * (q ^ m - 1) * (q ^ (m - 1) + q ^ ((m - 1) / 2)) / 2),
   ((q - 1) * q ^ (m - 1),
     (q ^ m - 1) * (q ^ (m - 1) + 1)),
   ((q - 1) * q ^ (m - 1) + q ^ ((m - 1) / 2),
     (q - 1) * (q ^ m - 1) * (q ^ (m - 1) - q ^ ((m - 1) / 2)) / 2)]

def table4 (q m : Nat) : List (Nat × Nat) :=
  [(0, 1),
   ((q - 1) * q ^ (m - 1) - q ^ ((m - 2) / 2),
     (q - 1) * (q ^ ((3 * m - 2) / 2) - q ^ ((m - 2) / 2))),
   ((q - 1) * q ^ (m - 1), q ^ m - 1),
   ((q - 1) * (q ^ (m - 1) + q ^ ((m - 2) / 2)),
     q ^ ((m - 2) / 2) * (q ^ m - q ^ ((m + 2) / 2) + q - 1))]

def claim_1 : Prop :=
  ∀ q m : Nat, PrimePower q → 1 < m →
    let n : Nat := q ^ m - 1
    let δ₂ : Nat := delta2 q m
    ∀ c : BCHCode q m,
      c.dimension = (if Odd m then 2 * m else 3 * m / 2) ∧
      c.minimumDistance ≥ δ₂ + 1 ∧
      ((q = 2 ∧ Odd m ∧
          c.minimumDistance = δ₂ + 1 ∧
          c.weightDistribution = table1 m) ∨
       (q = 2 ∧ ¬ Odd m ∧
          c.minimumDistance = δ₂ + 1 ∧
          c.weightDistribution = table2 m) ∨
       (Nat.Prime q ∧ q ≠ 2 ∧ Odd m ∧
          c.minimumDistance = δ₂ + 1 ∧
          c.weightDistribution = table3 q m ∧
          c.weightDistribution.length = 4) ∨
       (Nat.Prime q ∧ q ≠ 2 ∧ ¬ Odd m ∧
          c.minimumDistance = δ₂ + 1 ∧
          c.weightDistribution = table4 q m ∧
          c.weightDistribution.length = 4))

end Audit.A3424s5
