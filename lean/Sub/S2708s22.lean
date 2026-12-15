import Mathlib
import Audit.A2708
import Audit.A2708s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2708s22

theorem solution : Audit.A2708.claim_22 ↔ Audit.A2708s22.claim_1 := by
  constructor
  · intro _ m k B
    rfl
  · intro _ u hu hu2
    have hne : (2 : ℝ) * u ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hu)
    have h1 : 1 + 2 * u < Real.exp (2 * u) := by
      have h := Real.add_one_lt_exp hne
      linarith
    have hpos : (0 : ℝ) < 1 + 2 * u := by linarith
    have h3 : 1 / Real.exp (2 * u) < 1 / (1 + 2 * u) :=
      one_div_lt_one_div_of_lt hpos h1
    have h2 : 1 / (1 + 2 * u) ≤ 1 - u := by
      rw [div_le_iff₀ hpos]
      nlinarith [mul_nonneg hu.le (show (0 : ℝ) ≤ 1 - 2 * u by linarith)]
    have h4 : Real.exp (-2 * u) = 1 / Real.exp (2 * u) := by
      rw [show (-2 : ℝ) * u = -(2 * u) by ring, Real.exp_neg, inv_eq_one_div]
    rw [h4]
    exact lt_of_lt_of_le h3 h2

end Sub.S2708s22
