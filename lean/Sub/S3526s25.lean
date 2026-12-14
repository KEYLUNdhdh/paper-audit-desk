import Mathlib
import Audit.A3526
import Audit.A3526s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s25

theorem solution : Audit.A3526.claim_25 ↔ Audit.A3526s25.claim_1 := by
  have hmatch : ∀ (F : Finset (Finset ℕ)) (s : ℕ),
      Audit.A3526.matchNum F = s ↔ Audit.A3526s25.MatchingNumberEq F s := by
    intro F s
    unfold Audit.A3526.matchNum Audit.A3526s25.MatchingNumberEq
      Audit.A3526s25.MatchingLE Audit.A3526s25.PairwiseDisjointSets
    constructor
    · intro h
      constructor
      · intro S hSF hS
        have hmem : S ∈ F.powerset.filter
            (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨hSF, hS⟩
        have hle := Finset.le_sup (f := Finset.card) hmem
        rwa [h] at hle
      · have hne : (F.powerset.filter
            (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)).Nonempty := by
          refine ⟨∅, ?_⟩
          simp
        obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image _ Finset.card hne
        have hsup : (F.powerset.filter
            (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)).sup Finset.card
            = M.card :=
          le_antisymm (Finset.sup_le hmax) (Finset.le_sup hM)
        rw [Finset.mem_filter, Finset.mem_powerset] at hM
        refine ⟨M, hM.1, hM.2, ?_⟩
        rw [← hsup]
        exact h
    · intro h
      obtain ⟨hle, M, hMF, hMdisj, hMcard⟩ := h
      apply le_antisymm
      · apply Finset.sup_le
        intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        exact hle T hT.1 hT.2
      · have hmem : M ∈ F.powerset.filter
            (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨hMF, hMdisj⟩
        have hle2 := Finset.le_sup (f := Finset.card) hmem
        rwa [hMcard] at hle2
  constructor
  · intro h n k s i _hn hk hs hkn hi1 hik
    obtain ⟨h1, h2, h3, h4⟩ := h n k s hk hs hkn
    refine ⟨?_, h2, h3, h4⟩
    refine (hmatch _ _).mp ?_
    exact h1 i hi1 hik
  · intro h n k s hk hs hkn
    have hpos : 0 < k * (s + 1) := Nat.mul_pos hk (by omega)
    have hn : 0 < n := lt_of_lt_of_le hpos hkn
    obtain ⟨_, h2, h3, h4⟩ := h n k s 1 hn hk hs hkn (by omega) hk
    refine ⟨?_, h2, h3, h4⟩
    intro i hi1 hik
    obtain ⟨hm, _, _, _⟩ := h n k s i hn hk hs hkn hi1 hik
    refine (hmatch _ _).mpr ?_
    exact hm

end Sub.S3526s25
