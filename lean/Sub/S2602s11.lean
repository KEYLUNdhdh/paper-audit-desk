import Mathlib
import Audit.A2602
import Audit.A2602s11

set_option autoImplicit false

namespace Sub.S2602s11

theorem solution : Audit.A2602.claim_11 ↔ Audit.A2602s11.claim_1 := by
  have key : ∀ q m v : ℕ, 2 ≤ q → v ≤ m →
      q ^ (v + 1) = q * (q ^ m / q ^ (m - v)) ∧
      q * (q ^ m / q ^ (m - v)) =
        q * (⌊(q ^ m : ℚ) / (q ^ (m - v) : ℚ)⌋₊) := by
    intro q m v hq hv
    have hqpos : 0 < q := by omega
    have h1 : q ^ m = q ^ (m - v) * q ^ v := by
      rw [← pow_add]
      congr 1
      omega
    have hdiv : q ^ m / q ^ (m - v) = q ^ v := by
      rw [h1]
      exact Nat.mul_div_cancel_left _ (pow_pos hqpos _)
    have hqne : (q : ℚ) ≠ 0 := by
      exact_mod_cast (show q ≠ 0 by omega)
    have hne : (q : ℚ) ^ (m - v) ≠ 0 := pow_ne_zero _ hqne
    have hdivQ : (q ^ m : ℚ) / (q ^ (m - v) : ℚ) = (q : ℚ) ^ v := by
      have hcast : (q : ℚ) ^ m = (q : ℚ) ^ (m - v) * (q : ℚ) ^ v := by
        rw [← pow_add]
        congr 1
        omega
      rw [hcast]
      exact mul_div_cancel_left₀ _ hne
    have hfloor : ⌊(q ^ m : ℚ) / (q ^ (m - v) : ℚ)⌋₊ = q ^ v := by
      rw [hdivQ, ← Nat.cast_pow, Nat.floor_natCast]
    constructor
    · rw [hdiv, pow_succ']
    · rw [hdiv, hfloor]
  constructor
  · intro h q m v hq hm hv
    exact ⟨h q m v hq hm hv, (key q m v hq hv).2⟩
  · intro h q m v hq hm hv
    exact (h q m v hq hm hv).1

end Sub.S2602s11
