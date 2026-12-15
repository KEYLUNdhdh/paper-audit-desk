import Mathlib
import Audit.A2693
import Audit.A2693s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2693s4

set_option maxHeartbeats 3200000 in
theorem solution : Audit.A2693.claim_4 ↔ Audit.A2693s4.claim_1 := by
  have key : ∀ (x y : Fin 4 → ZMod 4),
      (∃ i, x i - y i = 2) ↔ ∃ i, y i - x i = 2 := by
    intro x y
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [show y i - x i = -(x i - y i) by ring, hi]
      decide
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [show x i - y i = -(y i - x i) by ring, hi]
      decide
  have e0 : Audit.A2693.setS0 = Audit.A2693s4.tS0 := by decide
  have e0p : Audit.A2693.setS0p = Audit.A2693s4.tS0p := by decide
  have e1 : Audit.A2693.setS1 = Audit.A2693s4.tS1 := by decide
  have e2 : Audit.A2693.setS2 = Audit.A2693s4.tS2 := by decide
  have e3 : Audit.A2693.setS3 = Audit.A2693s4.tS3 := by decide
  constructor
  · rintro ⟨g0, g0p, g1, g2, g3, hd, hc1, hc2, hc3⟩
    have s0 : Audit.A2693s4.cliqueStar Audit.A2693s4.tS0 := by
      intro x hx y hy hne
      rw [← e0] at hx hy
      obtain ⟨ha, hb⟩ := g0 x hx y hy hne
      exact ⟨(key x y).1 ha, hb⟩
    have s0p : Audit.A2693s4.cliqueStar Audit.A2693s4.tS0p := by
      intro x hx y hy hne
      rw [← e0p] at hx hy
      obtain ⟨ha, hb⟩ := g0p x hx y hy hne
      exact ⟨(key x y).1 ha, hb⟩
    have s1 : Audit.A2693s4.cliqueStar Audit.A2693s4.tS1 := by
      intro x hx y hy hne
      rw [← e1] at hx hy
      obtain ⟨ha, hb⟩ := g1 x hx y hy hne
      exact ⟨(key x y).1 ha, hb⟩
    have s2 : Audit.A2693s4.cliqueStar Audit.A2693s4.tS2 := by
      intro x hx y hy hne
      rw [← e2] at hx hy
      obtain ⟨ha, hb⟩ := g2 x hx y hy hne
      exact ⟨(key x y).1 ha, hb⟩
    have s3 : Audit.A2693s4.cliqueStar Audit.A2693s4.tS3 := by
      intro x hx y hy hne
      rw [← e3] at hx hy
      obtain ⟨ha, hb⟩ := g3 x hx y hy hne
      exact ⟨(key x y).1 ha, hb⟩
    have gc1 : Audit.A2693s4.cliqueG (Audit.A2693s4.tS0 ∪ Audit.A2693s4.tS2) := by
      intro x hx y hy hne
      rw [← e0, ← e2] at hx hy
      exact (key x y).1 (hc1 x hx y hy hne)
    have gc2 : Audit.A2693s4.cliqueG (Audit.A2693s4.tS0p ∪ Audit.A2693s4.tS2) := by
      intro x hx y hy hne
      rw [← e0p, ← e2] at hx hy
      exact (key x y).1 (hc2 x hx y hy hne)
    have gc3 : Audit.A2693s4.cliqueG (Audit.A2693s4.tS1 ∪ Audit.A2693s4.tS3) := by
      intro x hx y hy hne
      rw [← e1, ← e3] at hx hy
      exact (key x y).1 (hc3 x hx y hy hne)
    refine ⟨by decide, by decide, by decide, by decide, by decide,
      ⟨s0, s0p, s1, s2, s3⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨gc1, gc2, gc3⟩⟩
    · rw [← e0, ← e0p]
      simpa [Audit.A2693.tableB, Finset.disjoint_iff_inter_eq_empty] using hd 0 1 (by decide)
    · rw [← e0, ← e1]
      simpa [Audit.A2693.tableB, Finset.disjoint_iff_inter_eq_empty] using hd 0 2 (by decide)
    · rw [← e0, ← e2]
      simpa [Audit.A2693.tableB, Finset.disjoint_iff_inter_eq_empty] using hd 0 3 (by decide)
    · rw [← e0, ← e3]
      simpa [Audit.A2693.tableB, Finset.disjoint_iff_inter_eq_empty] using hd 0 4 (by decide)
    · rw [← e0p, ← e1]
      simpa [Audit.A2693.tableB, Finset.disjoint_iff_inter_eq_empty] using hd 1 2 (by decide)
    · rw [← e0p, ← e2]
      simpa [Audit.A2693.tableB, Finset.disjoint_iff_inter_eq_empty] using hd 1 3 (by decide)
    · rw [← e0p, ← e3]
      simpa [Audit.A2693.tableB, Finset.disjoint_iff_inter_eq_empty] using hd 1 4 (by decide)
    · rw [← e1, ← e2]
      simpa [Audit.A2693.tableB, Finset.disjoint_iff_inter_eq_empty] using hd 2 3 (by decide)
    · rw [← e1, ← e3]
      simpa [Audit.A2693.tableB, Finset.disjoint_iff_inter_eq_empty] using hd 2 4 (by decide)
    · rw [← e2, ← e3]
      simpa [Audit.A2693.tableB, Finset.disjoint_iff_inter_eq_empty] using hd 3 4 (by decide)
  · rintro ⟨-, -, -, -, -, hs, hd, hc⟩
    obtain ⟨s0, s0p, s1, s2, s3⟩ := hs
    obtain ⟨hc1, hc2, hc3⟩ := hc
    have c0 : Audit.A2693.cliqueGs Audit.A2693.setS0 := by
      intro a ha b hb hne
      rw [e0] at ha hb
      obtain ⟨ha', hb'⟩ := s0 a ha b hb hne
      exact ⟨(key b a).1 ha', hb'⟩
    have c0p : Audit.A2693.cliqueGs Audit.A2693.setS0p := by
      intro a ha b hb hne
      rw [e0p] at ha hb
      obtain ⟨ha', hb'⟩ := s0p a ha b hb hne
      exact ⟨(key b a).1 ha', hb'⟩
    have c1 : Audit.A2693.cliqueGs Audit.A2693.setS1 := by
      intro a ha b hb hne
      rw [e1] at ha hb
      obtain ⟨ha', hb'⟩ := s1 a ha b hb hne
      exact ⟨(key b a).1 ha', hb'⟩
    have c2 : Audit.A2693.cliqueGs Audit.A2693.setS2 := by
      intro a ha b hb hne
      rw [e2] at ha hb
      obtain ⟨ha', hb'⟩ := s2 a ha b hb hne
      exact ⟨(key b a).1 ha', hb'⟩
    have c3 : Audit.A2693.cliqueGs Audit.A2693.setS3 := by
      intro a ha b hb hne
      rw [e3] at ha hb
      obtain ⟨ha', hb'⟩ := s3 a ha b hb hne
      exact ⟨(key b a).1 ha', hb'⟩
    have gc1 : Audit.A2693.cliqueG (Audit.A2693.setS0 ∪ Audit.A2693.setS2) := by
      intro a ha b hb hne
      rw [e0, e2] at ha hb
      exact (key b a).1 (hc1 a ha b hb hne)
    have gc2 : Audit.A2693.cliqueG (Audit.A2693.setS0p ∪ Audit.A2693.setS2) := by
      intro a ha b hb hne
      rw [e0p, e2] at ha hb
      exact (key b a).1 (hc2 a ha b hb hne)
    have gc3 : Audit.A2693.cliqueG (Audit.A2693.setS1 ∪ Audit.A2693.setS3) := by
      intro a ha b hb hne
      rw [e1, e3] at ha hb
      exact (key b a).1 (hc3 a ha b hb hne)
    refine ⟨c0, c0p, c1, c2, c3, ?_, gc1, gc2, gc3⟩
    intro s t hst
    fin_cases s <;> fin_cases t <;> simp_all [Audit.A2693.tableB] <;> decide

end Sub.S2693s4
