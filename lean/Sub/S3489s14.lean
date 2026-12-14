import Mathlib
import Audit.A3489
import Audit.A3489s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3489s14

theorem solution : Audit.A3489.claim_14 ↔ Audit.A3489s14.claim_1 := by
  have h14 : ¬ Audit.A3489.claim_14 := by
    intro h
    have h2 := h (fun i => decide (i.1 ≠ 4))
    exact absurd h2 (by decide)
  have h1 : ¬ Audit.A3489s14.claim_1 := by
    intro h
    have h2 := h (fun i => if i = 5 then (-1 : ℤ) else 1) (by
      intro i hi
      by_cases h5 : i = 5 <;> simp [h5])
    exact absurd h2 (by decide)
  constructor
  · intro h
    exact absurd h h14
  · intro h
    exact absurd h h1

end Sub.S3489s14
