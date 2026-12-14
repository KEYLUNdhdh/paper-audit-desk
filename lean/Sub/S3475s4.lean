import Mathlib
import Audit.A3475
import Audit.A3475s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3475s4

theorem solution : Audit.A3475.claim_4 ↔ Audit.A3475s4.claim_1 := by
  constructor
  · intro h m K _ _ _ hK γ hγ c δ f hc hδ
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        rw [pow_zero] at hK
        have hsub : Subsingleton K := Fintype.card_le_one_iff_subsingleton.mp hK.le
        exact absurd (Subsingleton.elim γ 0) hγ
      · exact hm
    have h' := h m δ hm K hK γ c hγ hc f
    have hcu : ∀ g : K → K, Audit.A3475.cDiffUniformity g c = Audit.A3475s4.cDelta g c := by
      intro g
      unfold Audit.A3475.cDiffUniformity Audit.A3475s4.cDelta
      rw [← Finset.univ_product_univ, Finset.sup_product_left]
      rfl
    have hδ' : Audit.A3475.cDiffUniformity (fun x => f.eval x) c = δ := by
      rw [hcu]; exact hδ
    have hres := h' hδ'
    obtain ⟨h1, h2⟩ := hres
    constructor
    · intro htr
      have htr' : Audit.A3475.absTrace 2 m γ = 0 := htr
      have := h1 htr'
      rw [hcu] at this
      exact this
    · intro htr
      have htr' : Audit.A3475.absTrace 2 m γ ≠ 0 := htr
      have := h2 htr'
      rw [hcu] at this
      exact this
  · intro h m δ hm F _ _ _ hF γ c hγ hc f hδ
    have h' := h m F hF γ hγ c δ f hc
    have hcu : ∀ g : F → F, Audit.A3475.cDiffUniformity g c = Audit.A3475s4.cDelta g c := by
      intro g
      unfold Audit.A3475.cDiffUniformity Audit.A3475s4.cDelta
      rw [← Finset.univ_product_univ, Finset.sup_product_left]
      rfl
    have hδ' : Audit.A3475s4.cDelta (fun x => f.eval x) c = δ := by
      rw [← hcu]; exact hδ
    have hres := h' hδ'
    obtain ⟨h1, h2⟩ := hres
    constructor
    · intro htr
      have htr' : Audit.A3475s4.absTrace m γ = 0 := htr
      have := h1 htr'
      rw [← hcu] at this
      exact this
    · intro htr
      have htr' : Audit.A3475s4.absTrace m γ ≠ 0 := htr
      have := h2 htr'
      rw [← hcu] at this
      exact this

end Sub.S3475s4
