import Mathlib

set_option autoImplicit false

namespace Audit.A3348s96

open Finset
def ncount {K : Type} [Field K] [DecidableEq K] (D : Finset K) (k : Nat) (b : K) : Nat :=
  ((D.powersetCard k).filter (fun s => s.sum (fun x => x) = b)).card
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : K),
    let q := Fintype.card K
    (∃ m, 1 ≤ m ∧ m ≤ q ∧
      (∀ i, 1 ≤ i → i < m → ncount Finset.univ i b ≤ ncount Finset.univ (i + 1) b) ∧
      (∀ i, m ≤ i → i < q → ncount Finset.univ (i + 1) b ≤ ncount Finset.univ i b) ∧
      (∀ i, 1 ≤ i → i < q → ncount Finset.univ i b = ncount Finset.univ (q - i) b)) ∧
    (∃ m, 1 ≤ m ∧ m ≤ q - 1 ∧
      (∀ i, 1 ≤ i → i < m → ncount (Finset.univ.erase (0 : K)) i b ≤ ncount (Finset.univ.erase (0 : K)) (i + 1) b) ∧
      (∀ i, m ≤ i → i < q - 1 → ncount (Finset.univ.erase (0 : K)) (i + 1) b ≤ ncount (Finset.univ.erase (0 : K)) i b) ∧
      (∀ i, 1 ≤ i → i < q - 1 → ncount (Finset.univ.erase (0 : K)) i b = ncount (Finset.univ.erase (0 : K)) (q - 1 - i) b))

end Audit.A3348s96
