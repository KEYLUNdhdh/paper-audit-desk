import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3054s2

def isThreeEdgePath {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
    ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d ∧
    ∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = d

def threeEdgePathFree {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ X : Finset V, ¬ isThreeEdgePath (G.induce (X : Set V))

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 2 ≤ Fintype.card V →
    threeEdgePathFree G → (¬ G.Connected ∨ ¬ Gᶜ.Connected)

end Audit.A3054s2
