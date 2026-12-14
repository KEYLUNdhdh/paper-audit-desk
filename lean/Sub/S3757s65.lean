import Mathlib
import Audit.A3757
import Audit.A3757s65

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3757s65

open Audit

theorem solution : Audit.A3757.claim_65 ↔ Audit.A3757s65.claim_1 := by
  refine ⟨fun h => absurd h (by
    intro h
    obtain ⟨F, hF, -⟩ := h 1 one_pos
    have hnn : A3757.nonnegLaw (Finsupp.single 1 1 : A3757.Degrees) := by
      intro d
      rw [Finsupp.single_apply]
      split_ifs <;> norm_num
    have hsupp : (Finsupp.single 1 1 : A3757.Degrees).support.erase 0 = {1} := by
      rw [Finsupp.support_single_ne_zero _ (by norm_num)]
      decide
    have hextr : A3757.extremes (Finsupp.single 1 1 : A3757.Degrees) 1 1 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hsupp]; simp
      · rw [hsupp]; simp
      · intro i hi
        rw [hsupp] at hi
        simp only [Finset.mem_singleton] at hi
        subst hi
        exact ⟨le_refl 1, le_refl 1⟩
    have hrec := hF ⟨(Finsupp.single 1 1 : A3757.Degrees), hnn⟩
    simp only at hrec
    obtain ⟨-, h2⟩ := hrec
    obtain ⟨hsmall, -⟩ := h2 1 1 hextr
    obtain ⟨s, hs, -⟩ := hsmall (by
      simp only [Finsupp.single_eq_same]
      norm_num)
    have hneg : s.val 1 = -1 := by
      rw [hs]
      simp [A3757.takeSmall]
    have := s.property 1
    rw [hneg] at this
    norm_num at this), fun h => absurd h (by
    intro h
    have hnn : ∀ i : ℕ, 0 ≤ (fun _ : ℕ => (0 : ℚ)) i := fun _ => le_refl 0
    have hfin : ∃ N : ℕ, ∀ i, N < i → (fun _ : ℕ => (0 : ℚ)) i = 0 := ⟨0, fun _ _ => rfl⟩
    have hmm : A3757s65.IsMinMax (fun _ : ℕ => (0 : ℚ)) (-1) (-1) :=
      Or.inl ⟨rfl, rfl, fun _ => rfl⟩
    have h1 := (h (fun _ : ℕ => (0 : ℚ)) (-1) (-1) 1 (fun _ _ => 0) hnn hfin hmm one_pos).1 rfl
    norm_num at h1)⟩

end Sub.S3757s65
