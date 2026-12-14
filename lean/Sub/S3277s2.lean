import Mathlib
import Audit.A3277
import Audit.A3277s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3277s2

theorem solution : Audit.A3277.claim_2 ↔ Audit.A3277s2.claim_1 := by
  constructor
  · intro h
    exfalso
    have hc := h ℤ {0} {0, 1} {(0, 0), (0, 1)} 2
      (by
        unfold Audit.A3277.projectionHypotheses
        refine ⟨by norm_num, by decide, by decide, by decide, by decide, ?_⟩
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rfl
        · norm_num at hxy
        · norm_num at hxy
        · rfl)
      ⟨(0, 0, 1), by simp⟩
      ⟨(0, 0, 1), by simp⟩
      ⟨(0, 0, 1), by simp⟩
      ⟨(0, 0, 1), by simp⟩
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    have h01 : (0 : ℤ) = 1 := hc.2.2.2
    norm_num at h01
  · intro h
    exfalso
    have hc := @h (ULift ℤ) _ Set.univ Set.univ Set.univ
      (by intro p hp; simp)
      (ULift.up 0) (ULift.up 0) (ULift.up 1)
      (ULift.up 0) (ULift.up 0) (ULift.up 1)
      (ULift.up 0) (ULift.up 0) (ULift.up 1)
      (ULift.up 0) (ULift.up 0) (ULift.up 1)
      (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)
      rfl rfl rfl
    have h01 : (0 : ℤ) = 1 := congrArg ULift.down hc.2.2.2
    norm_num at h01

end Sub.S3277s2
