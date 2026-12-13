import Mathlib
import Audit.A2573
import Audit.A2573s15

set_option autoImplicit false

namespace Sub.S2573s15

theorem solution : Audit.A2573.claim_15 ↔ Audit.A2573s15.claim_1 := by
  constructor
  · intro _
    intro V inst F F' C
    refine ⟨?_, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rintro h ⟨s, a, _, hf⟩
      obtain ⟨l, hl, _, _⟩ := hf ∅ h
      simp at hl
    · unfold Audit.A2573s15.SatEquiv Audit.A2573s15.SatPres Audit.A2573s15.UnsatPres
      by_cases hA : Audit.A2573s15.SatisfiableF F <;> by_cases hB : Audit.A2573s15.SatisfiableF F' <;> simp [hA, hB]
    · intro hlog
      unfold Audit.A2573s15.SatPres
      by_cases hA : Audit.A2573s15.SatisfiableF F
      · refine Or.inr ⟨hA, ?_⟩
        obtain ⟨s, a, hc, hf⟩ := hA
        exact ⟨s, a, hc, hlog s a hc hf⟩
      · exact Or.inl hA
    · unfold Audit.A2573s15.SatPres Audit.A2573s15.UnsatPres
      by_cases hA : Audit.A2573s15.SatisfiableF F <;> by_cases hB : Audit.A2573s15.SatisfiableF F' <;> simp [hA, hB]
    · unfold Audit.A2573s15.UnsatPres
      by_cases hA : Audit.A2573s15.SatisfiableF F
      · exact Or.inl hA
      · refine Or.inr ⟨hA, ?_⟩
        rintro ⟨s, a, hc, hf⟩
        apply hA
        refine ⟨s, a, hc, ?_⟩
        intro D hD
        exact hf D (Finset.mem_insert.mpr (Or.inr hD))
    · unfold Audit.A2573s15.SatPres
      by_cases hA : Audit.A2573s15.SatisfiableF F
      · refine Or.inr ⟨hA, ?_⟩
        obtain ⟨s, a, hc, hf⟩ := hA
        refine ⟨s, a, hc, ?_⟩
        intro D hD
        exact hf D (Finset.mem_of_mem_erase hD)
      · exact Or.inl hA
  · intro _
    exact Audit.A2573.prove_claim_15

end Sub.S2573s15
