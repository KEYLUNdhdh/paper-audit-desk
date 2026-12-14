import Mathlib
import Audit.A3382
import Audit.A3382s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3382s3

theorem solution : Audit.A3382.claim_3 ↔ Audit.A3382s3.claim_1 := by
  apply iff_of_false
  · intro h
    have hinst := h Unit (Fin 2) (fun _ _ => false) 1 (by norm_num) 0 2
      ∅ {0, 1} ∅ ∅ ∅ {0, 1}
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)
      ⟨by simp, by intro v hv; simp⟩
    obtain ⟨_, h2⟩ := hinst
    have hbound := h2 (Or.inr rfl)
    norm_num [Fin.sum_univ_succ] at hbound
  · intro h
    have hinst := h (α := Fin 3) (fun _ _ => False)
      {0} {1, 2} ∅ {1, 2} ∅ ∅ 1 0 2
      (by decide) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)
      (by intro u hu v hv; simp)
      (by intro u hu v hv; simp)
      (by intro u hu v hv; simp)
    obtain ⟨_, h2⟩ := hinst
    have hB := h2 (Or.inr rfl) {1, 2} (by decide) (by decide)
      ⟨by decide, by decide⟩
    norm_num [Audit.A3382s3.antiCnt, Audit.A3382s3.commonNb,
      Finset.sum_pair, Finset.sum_singleton] at hB

end Sub.S3382s3
