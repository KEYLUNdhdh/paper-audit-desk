import Mathlib
import Audit.A2565
import Audit.A2565s6

set_option autoImplicit false

namespace Sub.S2565s6

theorem solution : Audit.A2565.claim_6 ↔ Audit.A2565s6.claim_1 := by
  constructor
  · intro _h6
    unfold Audit.A2565s6.claim_1
    intro n
    have fb : ∀ b : Bool, ¬ (b = true) → b = false := by
      intro b hb
      cases b
      · rfl
      · exact (hb rfl).elim
    have hmain : ∀ x : ℕ → Bool, Audit.A2565s6.SatisfiesFn n x ↔ (Audit.A2565s6.NoPythInPart (Audit.A2565s6.PosPart n x) ∧ Audit.A2565s6.NoPythInPart (Audit.A2565s6.NegPart n x)) := by
      intro x
      unfold Audit.A2565s6.SatisfiesFn Audit.A2565s6.NoPythInPart
      constructor
      · intro hsat
        constructor
        · intro a b c hpyth hall
          obtain ⟨ha, hb, hc⟩ := hall
          simp only [Audit.A2565s6.PosPart, Set.mem_setOf_eq] at ha hb hc
          obtain ⟨ha1, ha2, ha3⟩ := ha
          obtain ⟨hb1, hb2, hb3⟩ := hb
          obtain ⟨hc1, hc2, hc3⟩ := hc
          obtain ⟨h1, h2⟩ := hsat a b c ⟨ha1, ha2, hb1, hb2, hc1, hc2, hpyth⟩
          rcases h2 with h | h | h
          · exact h ha3
          · exact h hb3
          · exact h hc3
        · intro a b c hpyth hall
          obtain ⟨ha, hb, hc⟩ := hall
          simp only [Audit.A2565s6.NegPart, Set.mem_setOf_eq] at ha hb hc
          obtain ⟨ha1, ha2, ha3⟩ := ha
          obtain ⟨hb1, hb2, hb3⟩ := hb
          obtain ⟨hc1, hc2, hc3⟩ := hc
          obtain ⟨h1, h2⟩ := hsat a b c ⟨ha1, ha2, hb1, hb2, hc1, hc2, hpyth⟩
          rcases h1 with h | h | h
          · rw [ha3] at h
            simp at h
          · rw [hb3] at h
            simp at h
          · rw [hc3] at h
            simp at h
      · intro hNo a b c hbnd
        obtain ⟨ha1, ha2, hb1, hb2, hc1, hc2, hpyth⟩ := hbnd
        constructor
        · by_cases hta : x a = true
          · exact Or.inl hta
          · by_cases htb : x b = true
            · exact Or.inr (Or.inl htb)
            · by_cases htc : x c = true
              · exact Or.inr (Or.inr htc)
              · exfalso
                refine hNo.2 a b c hpyth ⟨?_, ?_, ?_⟩
                · simp only [Audit.A2565s6.NegPart, Set.mem_setOf_eq]
                  exact ⟨ha1, ha2, fb _ hta⟩
                · simp only [Audit.A2565s6.NegPart, Set.mem_setOf_eq]
                  exact ⟨hb1, hb2, fb _ htb⟩
                · simp only [Audit.A2565s6.NegPart, Set.mem_setOf_eq]
                  exact ⟨hc1, hc2, fb _ htc⟩
        · by_cases hta : x a = true
          · by_cases htb : x b = true
            · by_cases htc : x c = true
              · exfalso
                refine hNo.1 a b c hpyth ⟨?_, ?_, ?_⟩
                · simp only [Audit.A2565s6.PosPart, Set.mem_setOf_eq]
                  exact ⟨ha1, ha2, hta⟩
                · simp only [Audit.A2565s6.PosPart, Set.mem_setOf_eq]
                  exact ⟨hb1, hb2, htb⟩
                · simp only [Audit.A2565s6.PosPart, Set.mem_setOf_eq]
                  exact ⟨hc1, hc2, htc⟩
              · exact Or.inr (Or.inr htc)
            · exact Or.inr (Or.inl htb)
          · exact Or.inl hta
    refine ⟨?_, hmain, ?_⟩
    · constructor
      · rintro ⟨x, hx⟩
        obtain ⟨hpos, hneg⟩ := (hmain x).mp hx
        unfold Audit.A2565s6.PartitionWithoutPyth
        refine ⟨Audit.A2565s6.PosPart n x, Audit.A2565s6.NegPart n x, ?_, ?_, hpos, hneg⟩
        · intro i
          constructor
          · intro hi
            rcases hi with hi | hi
            · simp only [Audit.A2565s6.PosPart, Set.mem_setOf_eq] at hi
              exact ⟨hi.1, hi.2.1⟩
            · simp only [Audit.A2565s6.NegPart, Set.mem_setOf_eq] at hi
              exact ⟨hi.1, hi.2.1⟩
          · intro hi
            obtain ⟨hi1, hi2⟩ := hi
            cases hxi : x i
            · right
              simp only [Audit.A2565s6.NegPart, Set.mem_setOf_eq]
              exact ⟨hi1, hi2, hxi⟩
            · left
              simp only [Audit.A2565s6.PosPart, Set.mem_setOf_eq]
              exact ⟨hi1, hi2, hxi⟩
        · intro i hi
          obtain ⟨hp, hq⟩ := hi
          simp only [Audit.A2565s6.PosPart, Set.mem_setOf_eq] at hp
          simp only [Audit.A2565s6.NegPart, Set.mem_setOf_eq] at hq
          have hcontra := hp.2.2.symm.trans hq.2.2
          simp at hcontra
      · rintro ⟨P, Q, hcover, hdisj, hP, hQ⟩
        classical
        refine ⟨fun i => if i ∈ P then true else false, ?_⟩
        unfold Audit.A2565s6.SatisfiesFn
        intro a b c hbnd
        obtain ⟨ha1, ha2, hb1, hb2, hc1, hc2, hpyth⟩ := hbnd
        constructor
        · by_cases haP : a ∈ P
          · exact Or.inl (by simp [haP])
          · by_cases hbP : b ∈ P
            · exact Or.inr (Or.inl (by simp [hbP]))
            · by_cases hcP : c ∈ P
              · exact Or.inr (Or.inr (by simp [hcP]))
              · exfalso
                refine hQ a b c hpyth ⟨?_, ?_, ?_⟩
                · have hcov := (hcover a).mpr ⟨ha1, ha2⟩
                  rcases hcov with h | h
                  · exact absurd h haP
                  · exact h
                · have hcov := (hcover b).mpr ⟨hb1, hb2⟩
                  rcases hcov with h | h
                  · exact absurd h hbP
                  · exact h
                · have hcov := (hcover c).mpr ⟨hc1, hc2⟩
                  rcases hcov with h | h
                  · exact absurd h hcP
                  · exact h
        · by_cases haP : a ∈ P
          · by_cases hbP : b ∈ P
            · by_cases hcP : c ∈ P
              · exfalso
                exact hP a b c hpyth ⟨haP, hbP, hcP⟩
              · exact Or.inr (Or.inr (by simp [hcP]))
            · exact Or.inr (Or.inl (by simp [hbP]))
          · exact Or.inl (by simp [haP])
    · intro x i hi
      obtain ⟨hi1, hi2⟩ := hi
      constructor
      · simp only [Audit.A2565s6.PosPart, Set.mem_setOf_eq]
        constructor
        · intro h
          exact h.2.2
        · intro h
          exact ⟨hi1, hi2, h⟩
      · simp only [Audit.A2565s6.NegPart, Set.mem_setOf_eq]
        constructor
        · intro h
          exact h.2.2
        · intro h
          exact ⟨hi1, hi2, h⟩
  · intro _h1
    exact Audit.A2565.prove_claim_6

end Sub.S2565s6
