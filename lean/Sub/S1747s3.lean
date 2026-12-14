import Mathlib
import Audit.A1747
import Audit.A1747s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1747s3

set_option maxHeartbeats 1000000 in
theorem solution : Audit.A1747.claim_3 ↔ Audit.A1747s3.claim_1 := by
  apply iff_of_false
  · intro h
    have h1 := h 1 (by norm_num)
    have h2 : ¬ Audit.A1747.totalDistance 1 true
        = 107 + 92 * 1 + 126 * 1 ^ 2 + 338 * 1 ^ 3 := by
      decide
    exact h2 h1
  · intro h
    have h1 := h 1 (by norm_num)
    have h2 : ¬ Audit.A1747s3.GutmanIndex (Audit.A1747s3.O_n 1)
        = 107 + 92 * 1 + 126 * 1 ^ 2 + 338 * 1 ^ 3 := by
      decide
    exact h2 h1

end Sub.S1747s3
