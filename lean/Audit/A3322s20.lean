import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s20

noncomputable def edgeDist {V : Type} [DecidableEq V] (G : SimpleGraph V) (v : V) (e : Sym2 V) : Nat :=
  ((Sym2.toFinset e).image (fun a => G.dist v a)).min.getD 0

noncomputable def IsEdgeMetricGenerator {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e1 e2 : Sym2 V, e1 ∈ G.edgeSet → e2 ∈ G.edgeSet → e1 ≠ e2 →
    ∃ s ∈ S, edgeDist G s e1 ≠ edgeDist G s e2

noncomputable def edim {V : Type} [DecidableEq V] (G : SimpleGraph V) : Nat :=
  sInf {n : Nat | ∃ S : Finset V, IsEdgeMetricGenerator G S ∧ S.card = n}

noncomputable def maxDegree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Nat :=
  Finset.univ.sup (fun v => G.degree v)

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    Int.ceil (Real.logb 2 (maxDegree G : Real)) ≤ (edim G : Int)

end Audit.A3322s20
