import Mathlib
import Audit.A2676
import Audit.A2676s1

set_option autoImplicit false

namespace Sub.S2676s1

theorem solution : Audit.A2676.claim_1 ↔ Audit.A2676s1.claim_1 := by
  have hfilter_eq : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) (v : Fin n) [DecidablePred (G.Adj v)], S.filter (G.Adj v) = G.neighborFinset v ∩ S := by
    intro n G inst S v inst2
    ext w
    simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
  have key : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ), Audit.A2676.isDegenerate G d ↔ Audit.A2676s1.SubgraphDegreeBound G d := by
    intro n G inst d
    rw [Audit.A2676.isDegenerate_iff_finset]
    unfold Audit.A2676s1.SubgraphDegreeBound
    constructor
    · intro h S hS
      obtain ⟨v, hv, hcard⟩ := h S hS
      refine ⟨v, hv, ?_⟩
      rw [hfilter_eq] at hcard
      exact hcard
    · intro h S hS
      obtain ⟨v, hv, hcard⟩ := h S hS
      refine ⟨v, hv, ?_⟩
      rw [hfilter_eq]
      exact hcard
  have hiff_has : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ), Audit.A2676.hasDegeneracy G d ↔ Audit.A2676s1.HasDegeneracy G d := by
    intro n G inst d
    unfold Audit.A2676.hasDegeneracy Audit.A2676s1.HasDegeneracy
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(key G d).mp h1, ?_⟩
      intro d' hd' hsub
      exact h2 d' hd' ((key G d').mpr hsub)
    · rintro ⟨h1, h2⟩
      refine ⟨(key G d).mpr h1, ?_⟩
      intro d' hd' hsub
      exact h2 d' hd' ((key G d').mp hsub)
  have hedge : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.edgeFinset.card = G.edgeSet.ncard := by
    intro n G inst
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  constructor
  · intro hA n G inst d hHas
    have hhas : Audit.A2676.hasDegeneracy G d := (hiff_has G d).mpr hHas
    have hbound := hA n d G hhas
    rw [hedge G]
    exact hbound
  · intro hB n d G hdeg
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    have hHas : Audit.A2676s1.HasDegeneracy G d := (hiff_has G d).mp hdeg
    have hbound := hB n G d hHas
    rw [hedge G] at hbound
    exact hbound

end Sub.S2676s1
