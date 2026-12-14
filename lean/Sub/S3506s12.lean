import Mathlib
import Audit.A3506
import Audit.A3506s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3506s12

theorem solution : Audit.A3506.claim_12 ↔ Audit.A3506s12.claim_1 := by
  constructor
  · intro h d Δ p pᵢ hd hΔ hΔpos hp hpi
    rw [ge_iff_le, div_le_iff₀ hd] at hpi
    have h1 : p ≤ d * pᵢ := by linarith
    exact h p pᵢ Δ d (le_of_lt hp) hd hΔ h1
  · intro h p pi Δ d hp hd hΔ hppi
    by_cases hpos : 0 < p
    · have h1 : pi ≥ p / d := by
        rw [ge_iff_le, div_le_iff₀ hd]
        linarith
      exact h d Δ p pi hd hΔ (lt_of_lt_of_le hd hΔ) hpos h1
    · have hp0 : p = 0 := by
        push_neg at hpos
        exact le_antisymm hpos hp
      have hpi : 0 ≤ pi := by
        have h1 : 0 ≤ d * pi := le_trans hp hppi
        rcases mul_nonneg_iff.mp h1 with h2 | h2
        · exact h2.2
        · exact absurd h2.1 (not_le_of_gt hd)
      rw [hp0, zero_div]
      exact hpi

end Sub.S3506s12
