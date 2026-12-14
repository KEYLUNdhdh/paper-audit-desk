import Mathlib

set_option autoImplicit false

namespace Audit.A3322s5

noncomputable def edgeDist {V : Type*} (G : SimpleGraph V) (v : V) (e : Sym2 V) : Nat :=
  Nat.min (G.dist v e.out.1) (G.dist v e.out.2)

def isEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e1 e2 : Sym2 V, e1 ∈ G.edgeSet → e2 ∈ G.edgeSet → e1 ≠ e2 →
    ∃ s ∈ S, edgeDist G s e1 ≠ edgeDist G s e2

noncomputable def edim {V : Type*} (G : SimpleGraph V) : Nat :=
  sInf {k | ∃ S : Finset V, isEdgeMetricGenerator G S ∧ S.card = k}

def wheelRel (n : Nat) (x y : Option (Fin n)) : Prop :=
  (x.isNone = true ∧ y.isSome = true) ∨
    ∃ i j : Fin n, x = some i ∧ y = some j ∧ (i.val + 1) % n = j.val

def wheelGraph (n : Nat) : SimpleGraph (Option (Fin n)) :=
  SimpleGraph.fromRel (wheelRel n)

def claim_1 : Prop :=
  ∀ n : Nat, 3 ≤ n →
    ((n = 3 ∨ n = 4) → edim (wheelGraph n) = n) ∧
      (5 ≤ n → edim (wheelGraph n) = n - 1)

end Audit.A3322s5
