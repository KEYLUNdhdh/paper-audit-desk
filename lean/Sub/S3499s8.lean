import Mathlib
import Audit.A3499
import Audit.A3499s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3499s8

theorem solution : Audit.A3499.claim_8 ↔ Audit.A3499s8.claim_1 := by
  have h8 : ¬ Audit.A3499.claim_8 := by
    intro h
    have h9 := h [1] [1, 1, 2] 1 1 2 (by decide) (by decide) (by decide) rfl rfl
    exact absurd h9.1 (by decide)
  have h1 : ¬ Audit.A3499s8.claim_1 := by
    intro h
    have h9 := h ℕ (fun _ => 0) (fun _ => 0) (fun _ _ => 0) 1 1 0 0 0 0 (by decide) (by decide)
    exact absurd h9.1 (by decide)
  exact iff_of_false h8 h1

end Sub.S3499s8
