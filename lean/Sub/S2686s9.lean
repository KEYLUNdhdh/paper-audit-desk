import Mathlib
import Audit.A2686
import Audit.A2686s9

set_option autoImplicit false

namespace Sub.S2686s9

theorem solution : Audit.A2686.claim_9 ↔ Audit.A2686s9.claim_1 := by
  have polyR : ∀ x : ℝ, 2 ≤ x → x ^ 4 / 2 + x ≤ x ^ 2 * (x ^ 2 - x + 1) := by
    intro x hx
    have ht : 0 ≤ x - 2 := by linarith
    nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, ht]
  have polyQ : ∀ x : ℚ, 2 ≤ x → x ^ 4 / 2 + x ≤ x ^ 2 * (x ^ 2 - x + 1) := by
    intro x hx
    have ht : 0 ≤ x - 2 := by linarith
    nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, ht]
  constructor
  · intro _ q _hqprime hq2 n hn
    subst hn
    have hle : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
    have hcast : ((q ^ 2 * (q ^ 2 - q + 1) : ℕ) : ℝ)
        = (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - (q : ℝ) + 1) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
    rw [hcast]
    apply polyR
    exact_mod_cast hq2
  · intro _ q hq2
    have hx : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq2
    exact polyQ (q : ℚ) hx

end Sub.S2686s9
