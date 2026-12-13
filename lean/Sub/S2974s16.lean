import Mathlib
import Audit.A2974
import Audit.A2974s16

set_option autoImplicit false

namespace Sub.S2974s16

open Finset
theorem solution : Audit.A2974.claim_16 ↔ Audit.A2974s16.claim_1 := by
  have hA : Audit.A2974.claim_16 := by
    intro F huc hne
    have hpos : (Audit.A2974.positiveSizes F).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
      have hcard : 0 < A.card := Finset.card_pos.mpr ⟨x, hxA⟩
      refine ⟨A.card, ?_⟩
      unfold Audit.A2974.positiveSizes
      exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hcard⟩, rfl⟩
    have hmem := Finset.min'_mem (Audit.A2974.positiveSizes F) hpos
    obtain ⟨A, hAfilter, hAcard⟩ := Finset.mem_image.mp hmem
    obtain ⟨hAF, hApos⟩ := Finset.mem_filter.mp hAfilter
    have hmin_eq : Audit.A2974.minSize F = A.card := by
      unfold Audit.A2974.minSize
      rw [dif_pos hpos]
      rw [← hAcard]
    constructor
    · rw [hmin_eq]
      exact hApos
    · rw [hmin_eq]
      have hle1 : Audit.A2974.minSize F ≤ A.card := by
        unfold Audit.A2974.minSize
        rw [dif_pos hpos]
        exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hApos⟩, rfl⟩)
      have hsub : A ⊆ Audit.A2974.ground F := by
        intro y hy
        exact Finset.mem_biUnion.mpr ⟨A, hAF, by simpa using hy⟩
      have hle2 : A.card ≤ (Audit.A2974.ground F).card := Finset.card_le_card hsub
      rw [hmin_eq] at hle1
      omega
  have hs : Audit.A2974s16.claim_1 := by
    intro m F hm hsub hground huc
    have hS : {k | 1 ≤ k ∧ k ≤ m ∧ ∃ A ∈ F, A ∈ Audit.A2974s16.Mk m k}.Nonempty := by
      have h1 : (1 : ℕ) ∈ Finset.Icc 1 m := by simp [Finset.mem_Icc, hm]
      have h1g : (1 : ℕ) ∈ F.biUnion id := by rw [hground]; exact h1
      obtain ⟨A, hA, h1A⟩ := Finset.mem_biUnion.mp h1g
      have hAsub : A ⊆ Finset.Icc 1 m := by
        have := hsub hA
        exact Finset.mem_powerset.mp this
      have hcard1 : 1 ≤ A.card := Finset.one_le_card.mpr ⟨1, h1A⟩
      have hcardm : A.card ≤ m := by
        have hle := Finset.card_le_card hAsub
        have hcardIcc : (Finset.Icc 1 m).card = m := by simp
        omega
      refine ⟨A.card, hcard1, hcardm, A, hA, ?_⟩
      unfold Audit.A2974s16.Mk
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAsub, rfl⟩
    have hmem : Audit.A2974s16.Tfun m F ∈ {k | 1 ≤ k ∧ k ≤ m ∧ ∃ A ∈ F, A ∈ Audit.A2974s16.Mk m k} := by
      unfold Audit.A2974s16.Tfun
      exact Nat.sInf_mem hS
    exact ⟨hmem.1, hmem.2.1⟩
  exact iff_of_true hA hs

end Sub.S2974s16
