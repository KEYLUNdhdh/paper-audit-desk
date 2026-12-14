import Mathlib

set_option autoImplicit false

namespace Audit.A3348s86

open Finset Polynomial
def ham {K : Type} [Field K] [DecidableEq K] (D : Finset K) (u v : Polynomial K) : Nat :=
  (D.filter (fun x => Polynomial.eval x u ≠ Polynomial.eval x v)).card
def isdeep {K : Type} [Field K] [DecidableEq K] (D : Finset K) (k : Nat) (u : Polynomial K) : Prop :=
  (∀ v : Polynomial K, v.natDegree < k → D.card - k ≤ ham D u v) ∧
  ∃ v : Polynomial K, v.natDegree < k ∧ ham D u v = D.card - k
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (D : Finset K) (n k : Nat)
    (u : Polynomial K),
    D.card = n → n ≤ Fintype.card K → Fintype.card K - 1 ≤ n → 5 < Fintype.card K →
    u.natDegree = k + 1 → 2 < k → k < Fintype.card K - 3 →
    (¬ isdeep D k u ↔ ∀ b : K, ∃ x : Fin (k + 1) → K,
      Function.Injective x ∧ (∀ i, x i ∈ D) ∧ ∑ i, x i = b)

end Audit.A3348s86
