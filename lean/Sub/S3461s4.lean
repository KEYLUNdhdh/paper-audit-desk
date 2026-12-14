import Mathlib
import Audit.A3461
import Audit.A3461s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3461s4

theorem s4 : Audit.A3461s4.claim_1 := by
  intro V _ _ G _
  have totTrans : ∀ S : Finset V,
      Audit.A3461s4.isTotalDominating G S ↔
        Audit.A3461s4.isTransversal (Audit.A3461s4.openNeighborhoodEdges G) S := by
    intro S
    constructor
    · intro h e he
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨u, huS, hadj⟩ := h x
      exact ⟨u, huS, by simpa using hadj⟩
    · intro h v
      have hmem : (Finset.univ.filter fun u => G.Adj v u) ∈
          Audit.A3461s4.openNeighborhoodEdges G :=
        Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      obtain ⟨u, huS, hu⟩ := h _ hmem
      exact ⟨u, huS, by simpa using hu⟩
  have domClosed : ∀ S : Finset V,
      Audit.A3461s4.isDominating G S ↔
        Audit.A3461s4.isTransversal (Audit.A3461s4.closedNeighborhoodEdges G) S := by
    intro S
    constructor
    · intro h e he
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
      rcases (em (x ∈ S)) with hx | hx
      · exact ⟨x, hx, by simp⟩
      · obtain ⟨u, huS, hadj⟩ := h x hx
        exact ⟨u, huS, by simp [hadj]⟩
    · intro h v hv
      have hmem : (insert v (Finset.univ.filter fun u => G.Adj v u)) ∈
          Audit.A3461s4.closedNeighborhoodEdges G :=
        Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      obtain ⟨u, huS, hu⟩ := h _ hmem
      rcases Finset.mem_insert.mp hu with rfl | hadj
      · exact absurd huS hv
      · exact ⟨u, huS, by simpa using hadj⟩
  constructor
  · unfold Audit.A3461s4.totalDominationNumber Audit.A3461s4.transversalNumber
    apply le_antisymm
    · apply le_iInf₂
      intro T hT
      exact iInf₂_le T ((totTrans T).mpr hT)
    · apply le_iInf₂
      intro S hS
      exact iInf₂_le S ((totTrans S).mp hS)
  · unfold Audit.A3461s4.dominationNumber Audit.A3461s4.transversalNumber
    apply le_antisymm
    · apply le_iInf₂
      intro T hT
      exact iInf₂_le T ((domClosed T).mpr hT)
    · apply le_iInf₂
      intro S hS
      exact iInf₂_le S ((domClosed S).mp hS)

theorem a4 : Audit.A3461.claim_4 := by
  intro n G g t o c _ hg ht ho hc
  constructor
  · apply le_antisymm
    · obtain ⟨D, hn, hD, hl⟩ := ho.1
      rw [← hl]
      apply ht.2 D hn
      intro v
      exact hD (G v) ⟨v, rfl⟩
    · obtain ⟨D, hn, hD, hl⟩ := ht.1
      rw [← hl]
      apply ho.2 D hn
      intro H hH
      obtain ⟨v, rfl⟩ := hH
      exact hD v
  · apply le_antisymm
    · obtain ⟨D, hn, hD, hl⟩ := hc.1
      rw [← hl]
      apply hg.2 D hn
      intro v
      obtain ⟨u, huD, hu⟩ := hD (fun w => w = v ∨ G v w) ⟨v, rfl⟩
      rcases hu with rfl | hG
      · exact Or.inl huD
      · exact Or.inr ⟨u, huD, hG⟩
    · obtain ⟨D, hn, hD, hl⟩ := hg.1
      rw [← hl]
      apply hc.2 D hn
      intro H hH
      obtain ⟨v, rfl⟩ := hH
      rcases hD v with h | h
      · exact ⟨v, h, Or.inl rfl⟩
      · obtain ⟨u, huD, hG⟩ := h
        exact ⟨u, huD, Or.inr hG⟩

theorem solution : Audit.A3461.claim_4 ↔ Audit.A3461s4.claim_1 :=
  ⟨fun _ => s4, fun _ => a4⟩

end Sub.S3461s4
