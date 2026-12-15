import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s5

def cycleAdj (n : ℕ) (i j : Fin n) : Prop :=
  ((i.val + 1) % n = j.val) ∨ ((j.val + 1) % n = i.val)

def wheelRel (n : ℕ) : Option (Fin n) → Option (Fin n) → Prop
  | none, some _ => True
  | some _, none => True
  | some i, some j => cycleAdj n i j
  | none, none => False

def wheelGraph (n : ℕ) : SimpleGraph (Option (Fin n)) :=
  SimpleGraph.fromRel (wheelRel n)

def IsEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e1 : Sym2 V, e1 ∈ G.edgeSet →
    ∀ e2 : Sym2 V, e2 ∈ G.edgeSet → e1 ≠ e2 →
      ∃ a b c d : V, e1 = Sym2.mk a b ∧ e2 = Sym2.mk c d ∧
        ∃ w ∈ S, min (G.dist w a) (G.dist w b) ≠ min (G.dist w c) (G.dist w d)

def edimEq {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  (∃ S : Finset V, IsEdgeMetricGenerator G S ∧ S.card = k) ∧
    ∀ S : Finset V, IsEdgeMetricGenerator G S → k ≤ S.card

def claim_1 : Prop :=
  ∀ n : ℕ,
    ((n = 3 ∨ n = 4) → edimEq (wheelGraph n) n) ∧
    (5 ≤ n → edimEq (wheelGraph n) (n - 1))

end Audit.A3322s5
