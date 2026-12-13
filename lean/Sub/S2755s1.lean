import Mathlib
import Audit.A2755
import Audit.A2755s1

set_option autoImplicit false

namespace Sub.S2755s1

theorem solution : Audit.A2755.claim_1 ↔ Audit.A2755s1.claim_1 := by
  constructor
  · intro _
    intro V _ _ G k hk P Q hQP hP
    intro v hv
    have hsub : {u : V | u ∈ Q ∧ u ≠ v ∧ ¬ G.Adj v u} ⊆
        {u : V | u ∈ P ∧ u ≠ v ∧ ¬ G.Adj v u} := by
      intro x hx
      exact ⟨hQP hx.1, hx.2.1, hx.2.2⟩
    have hmono := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hvP := hP v (hQP hv)
    omega
  · intro _
    intro α _ E k P Q _ _ _ hPQ hQ v hv
    have hsub : Audit.A2755.PlexMissing E P v ⊆ Audit.A2755.PlexMissing E Q v := by
      intro x hx
      simp only [Audit.A2755.PlexMissing, Audit.A2755.PlexNonNeighboursIn,
        Finset.mem_filter] at hx ⊢
      exact ⟨hPQ hx.1, hx.2⟩
    have hcard := Finset.card_le_card hsub
    have hxv := hQ v (hPQ hv)
    exact le_trans hcard hxv

end Sub.S2755s1
