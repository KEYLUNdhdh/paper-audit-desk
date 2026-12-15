import Mathlib
import Audit.A2686
import Audit.A2686s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2686s17

theorem solution : Audit.A2686.claim_17 ↔ Audit.A2686s17.claim_1 := by
  constructor
  · intro h q eS hq heS
    have hqpos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast (show 0 < q by omega)
    have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    have heS' : (2 ^ 24 * (q : ℝ) ^ 2) ^ 2 / (64 * (q : ℝ)) ≤ eS := by
      push_cast
      push_cast at heS
      exact heS
    have hcast := h (q : ℝ) eS hqpos heS'
    have heq : ((2 ^ (24 : ℕ) * q ^ 2 : ℝ)) ^ 2 / (256 * q) = (2 ^ 40 : ℝ) * q ^ 3 := by
      push_cast
      field_simp
      ring
    constructor
    · rw [heq]
      linarith
    · exact heq
  · intro h q eS hq heS
    have hq0 : q ≠ 0 := ne_of_gt hq
    have heq : (2 ^ 24 * q ^ 2) ^ 2 / (64 * q) = 4 * (2 ^ 40 * q ^ 3) := by
      field_simp
      ring
    rw [heq] at heS
    linarith

end Sub.S2686s17
