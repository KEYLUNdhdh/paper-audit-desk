import Mathlib
import Audit.A3914
import Audit.A3914s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3914s21

theorem solution : Audit.A3914.claim_21 ↔ Audit.A3914s21.claim_1 := by
  have h1 : ¬ Audit.A3914.claim_21 := by
    intro h
    have := h 0
    simp at this
  have h2 : ¬ Audit.A3914s21.claim_1 := by
    intro h
    have hlast := h.2.2.2.2.2.2.2.2.2
    have := hlast 0
    simp at this
  exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

end Sub.S3914s21
