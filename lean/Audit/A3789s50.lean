import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s50

open scoped Classical

noncomputable def V_set {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.dist w v = k)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ w : V, (∀ v : V, G.degree v ≤ G.degree w) →
      ∀ k : ℕ, 1 ≤ k →
        ∀ v ∈ V_set G w k,
          (∀ u : V, G.Adj v u → u ∈ V_set G w (k - 1))
            ↔ (∀ u ∈ G.neighborFinset v, u ∈ V_set G w (k - 1))

end Audit.A3789s50
