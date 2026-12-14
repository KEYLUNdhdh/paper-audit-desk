import Mathlib
import Audit.A3591
import Audit.A3591s65

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3591s65

theorem solution : Audit.A3591.claim_65 ↔ Audit.A3591s65.claim_1 := by
  refine iff_of_false ?_ ?_
  · intro h
    have hspec := h Unit (fun _ => Unit) (fun _ => 0) (fun _ => 0)
      (fun _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩)
      (fun _ _ => by simp [Audit.A3591.sgDeg])
    have h0 : Audit.A3591.sgSize (Audit.A3591.sgCP (fun _ : Unit => (0 : Audit.A3591.SgM Unit))) = 0 := by
      simp [Audit.A3591.sgSize, Audit.A3591.sgDeg, Audit.A3591.sgCP]
    rw [h0] at hspec
    norm_num at hspec
  · intro h
    have hspec := h ⟨0, 1, 0, 0, -2⟩ ⟨rfl, rfl⟩
    norm_num at hspec

end Sub.S3591s65
