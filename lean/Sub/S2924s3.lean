import Mathlib
import Audit.A2924
import Audit.A2924s3

set_option autoImplicit false

namespace Sub.S2924s3

theorem solution : Audit.A2924.claim_3 ↔ Audit.A2924s3.claim_1 := by
  constructor
  · intro h n hn B hB
    have hh := h n hn
    have e1 : (1 / 20 : ℝ) * Real.log (n : ℝ) = Real.log (n : ℝ) / 20 := by ring
    have e2 : (1 / 21 : ℝ) * Real.log (n : ℝ) = Real.log (n : ℝ) / 21 := by ring
    rw [hB, e1, e2]
    exact hh
  · intro h n hn
    have e1 : (1 / 20 : ℝ) * Real.log (n : ℝ) = Real.log (n : ℝ) / 20 := by ring
    have e2 : (1 / 21 : ℝ) * Real.log (n : ℝ) = Real.log (n : ℝ) / 21 := by ring
    have h2 := h n hn (Finset.range ⌊Real.log (n : ℝ) / 20⌋₊) (by rw [Finset.card_range, e1])
    rw [Finset.card_range, e2] at h2
    exact h2

end Sub.S2924s3
