import Mathlib

set_option autoImplicit false

namespace Audit.A3111s23

open Classical in
noncomputable def signlessLaplacian {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Matrix V V ℝ :=
  Matrix.of fun i j => if i = j then (G.degree i : ℝ) else if G.Adj i j then 1 else 0
open Classical in
def isOddCycleSubgraph {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) : Prop :=
  ∃ S : Finset V, Odd S.card ∧ (∀ v : V, v ∈ S → H.degree v = 2) ∧
    (∀ v : V, v ∉ S → H.degree v = 0) ∧ ∀ u ∈ S, ∀ v ∈ S, Nonempty (H.Walk u v)
noncomputable def oddCycleCount {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  Nat.card {H : SimpleGraph V // H ≤ G ∧ isOddCycleSubgraph H}
def isBipartitePred {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : V → Bool, ∀ u v : V, G.Adj u v → f u ≠ f v
open Classical in
def isOddUnicyclic {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  (∀ u v : V, Nonempty (G.Walk u v)) ∧ G.edgeFinset.card = Fintype.card V ∧
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ Odd p.length
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Matrix.det (signlessLaplacian G) / 4 ≥ (oddCycleCount G : ℝ) ∧
    (Matrix.det (signlessLaplacian G) / 4 = (oddCycleCount G : ℝ) ↔
      (isBipartitePred G ∨ isOddUnicyclic G))

end Audit.A3111s23
