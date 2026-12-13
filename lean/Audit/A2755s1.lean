import Mathlib

set_option autoImplicit false

namespace Audit.A2755s1

def IsKPlex {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (P : Finset V) (k : ℕ) : Prop :=
  ∀ v ∈ P, (({u | u ∈ P ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard) + 1 ≤ k
def claim_1 : Prop :=
  ∀ {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (k : ℕ), 0 < k →
    ∀ P Q : Finset V, Q ⊆ P → IsKPlex G P k → IsKPlex G Q k

end Audit.A2755s1
