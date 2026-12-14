import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s28

noncomputable def indCount (V : Type) [Fintype V] [DecidableEq V]
    (Adj : V → V → Prop) [DecidableRel Adj] (k : Nat) : Nat :=
  (Finset.univ.filter (fun s : Finset V => s.card = k ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ Adj x y)).card

def claim_1 : Prop :=
  ∀ (N d k : Nat) (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = N →
    (∀ v : V, G.degree v = d) →
    G.Colorable 2 →
    indCount (Fin d × V) (fun a b => a.1 = b.1 ∧ G.Adj a.2 b.2) k ≤
      indCount (Fin (N / 2) × (Fin d ⊕ Fin d))
        (fun a b => a.1 = b.1 ∧
          ((∃ i j, a.2 = Sum.inl i ∧ b.2 = Sum.inr j) ∨
           (∃ i j, a.2 = Sum.inr i ∧ b.2 = Sum.inl j))) k

end Audit.A3613s28
