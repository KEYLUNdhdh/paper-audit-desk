import Mathlib
import Audit.A2573
import Audit.A2573s16

set_option autoImplicit false

namespace Sub.S2573s16

theorem solution : Audit.A2573.claim_16 ↔ Audit.A2573s16.claim_1 := by
  constructor
  · intro _
    intro V x n m a b F h1 h2 tau hcons hF
    have hC1 := hF _ h1
    have hC2 := hF _ h2
    obtain ⟨l1, hl1, ht1⟩ := hC1
    obtain ⟨l2, hl2, ht2⟩ := hC2
    have hkey : Audit.A2573s16.satsClause tau (Set.range a ∪ Set.range b) := by
      simp only [Set.mem_insert_iff] at hl1 hl2
      rcases hl1 with e1 | e1
      · rcases hl2 with e2 | e2
        · rw [e1] at ht1
          rw [e2] at ht2
          have hn := (hcons x true).mp ht1
          rw [hn] at ht2
          simp at ht2
        · exact ⟨l2, Or.inr e2, ht2⟩
      · exact ⟨l1, Or.inl e1, ht1⟩
    intro C hC
    have hCeq : C = Set.range a ∪ Set.range b := Finset.mem_singleton.mp hC
    rw [hCeq]
    exact hkey
  · intro _
    exact Audit.A2573.prove_claim_16

end Sub.S2573s16
