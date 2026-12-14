import Mathlib
import Audit.A3757
import Audit.A3757s66

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3757s66

theorem solution : Audit.A3757.claim_66 ↔ Audit.A3757s66.claim_1 := by
  apply iff_of_false
  · intro h
    have hr : Audit.A3757.nonnegLaw (Finsupp.single 1 (1 : ℚ)) := by
      intro d
      rw [Finsupp.single_apply]
      split <;> norm_num
    have hsupp : (Finsupp.single 1 (1 : ℚ)).support = {1} :=
      Finsupp.support_single_ne_zero _ one_ne_zero
    have nopeel : ∀ s : Audit.A3757.NonnegDegrees,
        ¬ Audit.A3757.legalPeel ⟨Finsupp.single 1 (1 : ℚ), hr⟩ s := by
      intro s hs
      obtain ⟨a, b, hab, hcase⟩ := hs
      obtain ⟨ha, hb, _⟩ := hab
      rw [hsupp] at ha hb
      simp only [Finset.mem_erase, Finset.mem_singleton] at ha hb
      obtain ⟨_, rfl⟩ := ha
      obtain ⟨_, rfl⟩ := hb
      have h1 : s.val 1 = -1 := by
        rcases hcase with ⟨_, hτ⟩ | ⟨_, hτ⟩
        · rw [hτ]
          simp only [Audit.A3757.takeSmall, Finsupp.sub_apply, Finsupp.single_eq_same]
          norm_num
        · rw [hτ]
          simp only [Audit.A3757.takeLarge, Finsupp.sub_apply, Finsupp.single_eq_same]
          norm_num
      have h2 := s.property 1
      rw [h1] at h2
      norm_num at h2
    obtain ⟨⟨t, ht, hts⟩, _⟩ := h ⟨Finsupp.single 1 (1 : ℚ), hr⟩
    rcases Relation.ReflTransGen.cases_head ht with heq | ⟨c, hc, _⟩
    · subst heq
      have hmem : (1 : ℕ) ∈ (Finsupp.single 1 (1 : ℚ)).support.erase 0 := by
        rw [hsupp]
        simp
      rw [hts] at hmem
      exact absurd hmem (Finset.notMem_empty 1)
    · exact nopeel c hc
  · intro h
    have hρ : ∀ i : ℕ, 0 ≤ (fun i => if i = 1 then (1 : ℚ) else 0) i := by
      intro i
      by_cases hi : i = 1 <;> simp [hi]
    have hbdd : ∃ N : ℕ, ∀ i, N < i → (fun i => if i = 1 then (1 : ℚ) else 0) i = 0 := by
      refine ⟨1, ?_⟩
      intro i hi
      have hne : i ≠ 1 := by omega
      simp [hne]
    have hmm : Audit.A3757s66.IsMinMax (fun i => if i = 1 then (1 : ℚ) else 0) 1 1 := by
      right
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
      · intro i hi
        by_cases h2 : i = 1
        · subst h2
          norm_num
        · simp [h2] at hi
      · intro i hi
        by_cases h2 : i = 1
        · subst h2
          norm_num
        · simp [h2] at hi
    have hlam : (0 : ℝ) < 1 := one_pos
    have hcond : (1 : ℤ) ≠ -1 ∧
        ((1 : ℤ) : ℚ) * (fun i => if i = 1 then (1 : ℚ) else 0) (1 : ℤ).toNat ≤
        ((1 : ℤ) : ℚ) * (fun i => if i = 1 then (1 : ℚ) else 0) (1 : ℤ).toNat :=
      ⟨by norm_num, le_refl _⟩
    have hss := (h (fun i => if i = 1 then (1 : ℚ) else 0) 1 1 1 hρ hbdd hmm hlam).1 hcond
    have hsub := hss.1
    have hnotsub : ¬ Audit.A3757s66.supportSet (fun i => if i = 1 then (1 : ℚ) else 0) ⊆
        Audit.A3757s66.supportSet
          (Audit.A3757s66.upd1 (fun i => if i = 1 then (1 : ℚ) else 0) 1 1) := hsub.2
    apply hnotsub
    intro i hi
    have hi1 : i = 1 := by
      by_contra hne
      simp [Audit.A3757s66.supportSet, hne] at hi
    subst hi1
    norm_num [Audit.A3757s66.supportSet, Audit.A3757s66.upd1]

end Sub.S3757s66
