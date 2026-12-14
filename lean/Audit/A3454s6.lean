import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s6

def weight {K : Type} [Zero K] [DecidableEq K] {n : Nat} (v : Fin n → K) : Nat :=
  (Finset.univ.filter fun i => v i ≠ 0).card

def HasParams (K : Type) [Field K] [DecidableEq K] {n : Nat}
    (C : Submodule K (Fin n → K)) (k d : Nat) : Prop :=
  Module.finrank K C = k ∧
  (∀ v : Fin n → K, v ∈ C → v ≠ 0 → d ≤ weight v) ∧
  (k ≠ 0 → ∃ v : Fin n → K, v ∈ C ∧ v ≠ 0 ∧ weight v = d)

def IsEuclideanLCD (K : Type) [Field K] {n : Nat}
    (C : Submodule K (Fin n → K)) : Prop :=
  ∀ v : Fin n → K, v ∈ C →
    (∀ w : Fin n → K, w ∈ C → ∑ i : Fin n, v i * w i = 0) → v = 0

def claim_1 : Prop :=
  ∀ (p m n k d : Nat) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → 0 < m → Fintype.card K = p ^ m →
    ((p = 2 → (k ≤ p ^ m - 2 ∨ n - k ≤ p ^ m - 2)) ∧
      (Odd p → (k ≤ (p ^ m - 3) / 2 ∨ n - k ≤ (p ^ m - 3) / 2))) →
    (∃ C : Submodule K (Fin n → K), HasParams K C k d) →
    ∃ C : Submodule K (Fin n → K), HasParams K C k d ∧ IsEuclideanLCD K C

end Audit.A3454s6
