import Mathlib

set_option autoImplicit false

namespace Audit.A2878s14

noncomputable def edgeCountSimple {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  letI : DecidableRel G.Adj := Classical.decRel _
  (Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2 ∧ G.Adj q.1 q.2)).card

noncomputable def turanEdgeCount (n p : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin n), G.Colorable p ∧ k = edgeCountSimple G}

def claim_1 : Prop :=
  ∀ (n p : ℕ) (t : ℤ) (G : SimpleGraph (Fin n)),
    1 ≤ n →
    1 ≤ p →
    0 ≤ t →
    (¬ ∃ s : Finset (Fin n), s.card = p + 1 ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b) →
    (edgeCountSimple G : ℤ) = (turanEdgeCount n p : ℤ) - t →
    ∃ H0 : SimpleGraph (Fin n),
      H0 ≤ G ∧ H0.Colorable p ∧ (edgeCountSimple H0 : ℤ) ≥ (edgeCountSimple G : ℤ) - t

end Audit.A2878s14
