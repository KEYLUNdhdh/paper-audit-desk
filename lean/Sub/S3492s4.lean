import Mathlib
import Audit.A3492
import Audit.A3492s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3492s4

theorem solution : Audit.A3492.claim_4 ↔ Audit.A3492s4.claim_1 := by
  apply Iff.intro
  · intro h
    exfalso
    have hcounter := h (α := ℕ) 2 ∅ [0] (by norm_num) (Or.inl rfl)
    have hcost : Audit.A3492.markerExpectedCost 2 (∅ : Finset ℕ) ∅ [0] = 1 := by
      simp [Audit.A3492.markerExpectedCost]
    have hclean : Audit.A3492.cleanCount 2 (∅ : Finset ℕ) [0] = 1 := by
      simp [Audit.A3492.cleanCount, Audit.A3492.cleanCountFrom, Audit.A3492.phaseStep]
    have hharm : Audit.A3492.harmonicNum 2 = 3 / 2 := by
      norm_num [Audit.A3492.harmonicNum, Finset.sum_range_succ]
    rw [hcost, hclean, hharm] at hcounter
    norm_num at hcounter
  · intro h
    exfalso
    have hcounter := h 2 0 1
    have hharm : Audit.A3492s4.harmK 2 = 3 / 2 := by
      norm_num [Audit.A3492s4.harmK, Finset.sum_range_succ]
    rw [hharm] at hcounter
    norm_num at hcounter

end Sub.S3492s4
