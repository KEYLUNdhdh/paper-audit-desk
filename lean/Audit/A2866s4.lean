import Mathlib

set_option autoImplicit false

namespace Audit.A2866s4

def IsMaximalClique {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsClique S ∧ ∀ T : Set V, G.IsClique T → S ⊆ T → T ⊆ S

def claim_1 : Prop :=
  ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n),
    (∀ i : Fin n, {w : Fin n | G.Adj (e i) w ∧ i.val < (e.symm w).val}.ncard ≤ d) →
    ∃ L : List (Set (Fin n)), L.Nodup ∧ ∀ S : Set (Fin n), S ∈ L ↔ IsMaximalClique G S

end Audit.A2866s4
