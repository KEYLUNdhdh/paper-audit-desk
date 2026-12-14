import Mathlib

set_option autoImplicit false

namespace Audit.A3348s58

open Finset Polynomial
def unimod (a : Nat → Real) (n : Nat) : Prop :=
  ∃ m, m ≤ n ∧ (∀ i, i < m → a i ≤ a (i + 1)) ∧ (∀ i, m ≤ i → i < n → a (i + 1) ≤ a i)
def aseq (p q c k j : Nat) : Real :=
  ((k + c - 2 - j).choose (c - 2) : Real) * (((q / p - 1).choose (j / p)) : Real)
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (c k j : Nat),
    2 ≤ c → (2 : Nat) ≤ k → j ≤ k →
    let p := ringChar K
    let q := Fintype.card K
    unimod (fun t => aseq p q c k t) k

end Audit.A3348s58
