import Mathlib
import Audit.A2686
import Audit.A2686s13

set_option autoImplicit false

namespace Sub.S2686s13

theorem solution : Audit.A2686.claim_13 ↔ Audit.A2686s13.claim_1 := by
  constructor
  · intro h q hq
    have h1 := h q hq
    have h2 : ((((2 ^ 24 * (q : ℚ) ^ 2) ^ 2) / (64 * (q : ℚ))) : ℝ) ≤ (((( ((q : ℚ) - 1) * (2 ^ 24 * (q : ℚ) ^ 2) - (q : ℚ) ^ 3 - 1) * (((q : ℚ) - 1) * (2 ^ 24 * (q : ℚ) ^ 2) - (q : ℚ) ^ 3 - 1 - ((q : ℚ) ^ 3 + 1))) / 8) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    dsimp only
    linarith
  · intro h q hq
    have h1 := h q hq
    dsimp only at h1
    have h2 : ((((2 ^ 24 * (q : ℚ) ^ 2) ^ 2) / (64 * (q : ℚ))) : ℝ) ≤ (((( ((q : ℚ) - 1) * (2 ^ 24 * (q : ℚ) ^ 2) - (q : ℚ) ^ 3 - 1) * (((q : ℚ) - 1) * (2 ^ 24 * (q : ℚ) ^ 2) - (q : ℚ) ^ 3 - 1 - ((q : ℚ) ^ 3 + 1))) / 8) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2

end Sub.S2686s13
