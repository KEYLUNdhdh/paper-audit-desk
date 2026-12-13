import Mathlib
import Audit.A2573
import Audit.A2573s3

set_option autoImplicit false

namespace Sub.S2573s3

theorem solution : Audit.A2573.claim_3 ↔ Audit.A2573s3.claim_1 := by
  have key : ∀ n : ℕ, Audit.A2573s3.EveryTwoPartPartitionContainsPythagoreanTriple n ↔ ¬ Audit.A2573.Two n := by
    intro n
    constructor
    · intro hEvery hTwo
      obtain ⟨f, hf⟩ := hTwo
      have hSsub : {x : ℕ | 1 ≤ x ∧ x ≤ n ∧ f x = true} ⊆ Set.Icc 1 n := by
        intro x hx
        exact Set.mem_Icc.mpr ⟨hx.1, hx.2.1⟩
      rcases hEvery _ hSsub with h | h
      · obtain ⟨a, b, c, ha0, hb0, hc0, haS, hbS, hcS, heq⟩ := h
        exact hf a b c ⟨⟨ha0, hb0, hc0, heq⟩, haS.2.1, hbS.2.1, hcS.2.1⟩ ⟨by rw [haS.2.2, hbS.2.2], by rw [hbS.2.2, hcS.2.2]⟩
      · obtain ⟨a, b, c, ha0, hb0, hc0, haS, hbS, hcS, heq⟩ := h
        have haL := Set.mem_Icc.mp haS.1
        have hbL := Set.mem_Icc.mp hbS.1
        have hcL := Set.mem_Icc.mp hcS.1
        have hd : ∀ b0 : Bool, b0 = false ∨ b0 = true := by
          intro b0
          cases b0 <;> simp
        have hfa : f a = false := by
          rcases hd (f a) with h0 | h0
          · exact h0
          · exact (haS.2 ⟨haL.1, haL.2, h0⟩).elim
        have hfb : f b = false := by
          rcases hd (f b) with h0 | h0
          · exact h0
          · exact (hbS.2 ⟨hbL.1, hbL.2, h0⟩).elim
        have hfc : f c = false := by
          rcases hd (f c) with h0 | h0
          · exact h0
          · exact (hcS.2 ⟨hcL.1, hcL.2, h0⟩).elim
        exact hf a b c ⟨⟨ha0, hb0, hc0, heq⟩, haL.2, hbL.2, hcL.2⟩ ⟨by rw [hfa, hfb], by rw [hfb, hfc]⟩
    · intro hNotTwo S hSsub
      classical
      by_cases h1 : Audit.A2573s3.ContainsPythagoreanTriple S
      · exact Or.inl h1
      · right
        by_cases h2 : Audit.A2573s3.ContainsPythagoreanTriple (Set.Icc 1 n \ S)
        · exact h2
        · exfalso
          apply hNotTwo
          refine ⟨fun x => if x ∈ S then true else false, ?_⟩
          intro a b c hTrip hEq
          obtain ⟨hPy, ha_le, hb_le, hc_le⟩ := hTrip
          obtain ⟨ha0, hb0, hc0, heq⟩ := hPy
          by_cases haS : a ∈ S
          · by_cases hbS : b ∈ S
            · by_cases hcS : c ∈ S
              · exact h1 ⟨a, b, c, ha0, hb0, hc0, haS, hbS, hcS, heq⟩
              · simp [haS, hbS, hcS] at hEq
            · simp [haS, hbS] at hEq
          · by_cases hbS : b ∈ S
            · simp [haS, hbS] at hEq
            · by_cases hcS : c ∈ S
              · simp [haS, hbS, hcS] at hEq
              · exact h2 ⟨a, b, c, ha0, hb0, hc0, ⟨Set.mem_Icc.mpr ⟨ha0, ha_le⟩, haS⟩, ⟨Set.mem_Icc.mpr ⟨hb0, hb_le⟩, hbS⟩, ⟨Set.mem_Icc.mpr ⟨hc0, hc_le⟩, hcS⟩, heq⟩
  constructor
  · intro h n hn hEvery m hm
    have hNotTwo : ¬ Audit.A2573.Two n := (key n).mp hEvery
    exact (key m).mpr (h n hn hNotTwo m hm)
  · intro h n hn hNotTwo m hm
    have hEvery : Audit.A2573s3.EveryTwoPartPartitionContainsPythagoreanTriple n := (key n).mpr hNotTwo
    exact (key m).mp (h n hn hEvery m hm)

end Sub.S2573s3
