import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2878s2

def completeMultipartite {n p : ℕ} (c : Fin n → Fin p) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ c u ≠ c v
  symm := ⟨fun u v h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

noncomputable def edgeCard {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  G.edgeSet.ncard

noncomputable def turanEdges (n p : ℕ) : ℕ :=
  Finset.univ.sup fun c : Fin n → Fin p => edgeCard (completeMultipartite c)

noncomputable def symdiffCard {n : ℕ} (G H : SimpleGraph (Fin n)) : ℕ :=
  ((G.edgeSet \ H.edgeSet) ∪ (H.edgeSet \ G.edgeSet)).ncard

def claim_1 : Prop :=
  ∀ (n p t : ℕ) (G : SimpleGraph (Fin n)),
    1 ≤ n →
    1 ≤ p →
    (¬ ∃ f : Fin (p + 1) → Fin n,
      Function.Injective f ∧ ∀ i j : Fin (p + 1), i ≠ j → G.Adj (f i) (f j)) →
    (edgeCard G : ℤ) ≥ (turanEdges n p : ℤ) - (t : ℤ) →
    ∃ c : Fin n → Fin p,
      symdiffCard G (completeMultipartite c) ≤ 3 * t

end Audit.A2878s2
