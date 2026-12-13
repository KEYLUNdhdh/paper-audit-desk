import Mathlib

set_option autoImplicit false

namespace Audit.A2755s3

def IsKPlex {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (P : Finset V) (k : ℕ) : Prop :=
  ∀ v ∈ P, (({u | u ∈ P ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard) + 1 ≤ k
def IsSucc1 {V : Type*} (G : SimpleGraph V) (idx : V → ℕ) (vi : V) (u : V) : Prop :=
  G.Adj vi u ∧ idx vi < idx u
def IsSucc2 {V : Type*} (G : SimpleGraph V) (idx : V → ℕ) (vi : V) (u : V) : Prop :=
  G.dist vi u = 2 ∧ idx vi < idx u
def IsLeaded {V : Type*} (idx : V → ℕ) (vi : V) (P : Finset V) : Prop :=
  vi ∈ P ∧ ∀ u ∈ P, u ≠ vi → idx vi < idx u
def claim_1 : Prop :=
  ∀ {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (k : ℕ) (idx : V → ℕ) (vi : V),
    0 < k → Function.Injective idx →
    ∀ P : Finset V, IsKPlex G P k → IsLeaded idx vi P → 2 * (k : ℤ) - 1 ≤ (P.card : ℤ) →
    (∀ x ∈ P, x = vi ∨ IsSucc1 G idx vi x ∨ IsSucc2 G idx vi x) ∧
    (( ({x | x ∈ P ∧ IsSucc2 G idx vi x} : Set V).ncard : ℤ) ≤ (k : ℤ) - 1)

end Audit.A2755s3
