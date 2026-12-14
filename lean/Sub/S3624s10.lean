import Mathlib
import Audit.A3624
import Audit.A3624s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3624s10

theorem solution : Audit.A3624.claim_10 ↔ Audit.A3624s10.claim_1 := by
  constructor
  · intro h n r x A hr hA hxA
    have h2 := h n r x A (by omega) hA hxA
    have hfilter : (Audit.A3624.kneserVerts n r).filter (fun B => x ∈ B ∧ Disjoint A B)
        = (Finset.powersetCard r Finset.univ).filter (fun B => x ∈ B ∧ Disjoint B A) := by
      apply Finset.filter_congr
      intro B _
      exact and_congr_right fun _ => disjoint_comm
    rw [← hfilter]
    exact h2
  · intro h n r x A hr hA hxA
    rcases (show r = 1 ∨ 2 ≤ r by omega) with h1 | h2
    · subst h1
      have hset : (Audit.A3624.kneserVerts n 1).filter (fun B => x ∈ B ∧ Disjoint A B)
          = {{x}} := by
        ext B
        simp only [Audit.A3624.kneserVerts, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.mem_singleton]
        constructor
        · intro hB
          obtain ⟨⟨_, hcard⟩, hxB, _⟩ := hB
          rw [Finset.card_eq_one] at hcard
          obtain ⟨y, hy⟩ := hcard
          rw [hy, Finset.mem_singleton] at hxB
          rw [hy, hxB]
        · intro hB
          rw [hB]
          exact ⟨⟨Finset.subset_univ _, by simp⟩, Finset.mem_singleton_self x,
            Finset.disjoint_singleton_right.mpr hxA⟩
      rw [hset, Finset.card_singleton]
      exact (Nat.choose_zero_right _).symm
    · have h3 := h n r x A h2 hA hxA
      have hfilter : (Audit.A3624.kneserVerts n r).filter (fun B => x ∈ B ∧ Disjoint A B)
          = (Finset.powersetCard r Finset.univ).filter (fun B => x ∈ B ∧ Disjoint B A) := by
        apply Finset.filter_congr
        intro B _
        exact and_congr_right fun _ => disjoint_comm
      rw [hfilter]
      exact h3

end Sub.S3624s10
