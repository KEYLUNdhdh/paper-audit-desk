import Mathlib

set_option autoImplicit false

namespace Audit.A3348s87

open Finset Polynomial
def ham {K : Type} [Field K] [DecidableEq K] (D : Finset K) (u v : Polynomial K) : Nat :=
  (D.filter (fun x => Polynomial.eval x u ≠ Polynomial.eval x v)).card
def isdeep {K : Type} [Field K] [DecidableEq K] (D : Finset K) (k : Nat) (u : Polynomial K) : Prop :=
  (∀ v : Polynomial K, v.natDegree < k → D.card - k ≤ ham D u v) ∧
  ∃ v : Polynomial K, v.natDegree < k ∧ ham D u v = D.card - k
def claim_1 : Prop :=
  ∀ c : Nat, ∃ Q0 : Nat, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (D : Finset K) (k : Nat) (u : Polynomial K),
    Q0 ≤ Fintype.card K → D.card + c = Fintype.card K →
    u.natDegree = k + 1 → 2 < k → k + 3 < Fintype.card K →
    ¬ isdeep D k u

end Audit.A3348s87
