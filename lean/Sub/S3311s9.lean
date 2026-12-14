import Mathlib
import Audit.A3311
import Audit.A3311s9

set_option autoImplicit false

namespace Sub.S3311s9

theorem solution : Audit.A3311.claim_9 ↔ Audit.A3311s9.claim_1 := by
  have hR : Audit.A3311.claim_9 := by
    intro x hx
    field_simp [hx]
    ring
  have hQ : Audit.A3311s9.claim_1 := by
    intro x hx
    show x ^ 3 * (8 * ((x ^ 2 + 1) / (2 * x)) ^ 3 + 8 * ((x ^ 2 + 1) / (2 * x)) ^ 2 +
      6 * ((x ^ 2 + 1) / (2 * x)) + 1) =
      x ^ 6 + 2 * x ^ 5 + 6 * x ^ 4 + 5 * x ^ 3 + 6 * x ^ 2 + 2 * x + 1
    field_simp [hx]
    ring
  exact ⟨fun _ => hQ, fun _ => hR⟩

end Sub.S3311s9
