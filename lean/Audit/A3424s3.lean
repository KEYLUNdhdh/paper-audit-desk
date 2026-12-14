import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s3

def IsPrimePower (q : Nat) : Prop :=
  ∃ p e : Nat, Nat.Prime p ∧ p ^ e = q

structure LinearCode where
  length : Nat
  dimension : Nat
  distance : Nat

def NarrowSensePrimitiveBCHCode (q m δ : Nat) : LinearCode where
  length := q ^ m - 1
  dimension := 0
  distance := 0

def PrimitiveBCHCode (q m δ : Nat) : LinearCode where
  length := q ^ m - 1
  dimension := 0
  distance := 0

def HasParameters (C : LinearCode) (n k d : Nat) : Prop :=
  C.length = n ∧ C.dimension = k ∧ C.distance = d

def GriesmerBound (q n k d : Nat) : Prop :=
  (∑ i ∈ Finset.range k, Nat.ceil (d / q ^ i)) ≤ n

def claim_1 : Prop :=
  ∀ q m : Nat,
    IsPrimePower q →
    1 < m →
    let n := q ^ m - 1
    let δ1 := (q - 1) * q ^ (m - 1) - 1
    HasParameters (PrimitiveBCHCode q m δ1) n m (δ1 + 1) ∧
      GriesmerBound q n m (δ1 + 1) ∧
      HasParameters (NarrowSensePrimitiveBCHCode q m δ1) n (m + 1) δ1 ∧
      GriesmerBound q n (m + 1) δ1

end Audit.A3424s3
