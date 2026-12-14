import Mathlib
import Audit.A3465
import Audit.A3465s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3465s16

theorem solution : Audit.A3465.claim_16 ↔ Audit.A3465s16.claim_1 := by
  have h16 : ¬ Audit.A3465.claim_16 := by
    intro h
    have key : ∀ m : ℕ, 100000000 ≤ m → Even m → False := by
      intro m hm hmev
      have hmR : (100000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hsqrt : Real.sqrt (1 / 100000000 : ℝ) = 1 / 10000 := by
        rw [show (1 / 100000000 : ℝ) = (1 / 10000) ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      have hev1 : Even (m - 2) := by
        obtain ⟨t, ht⟩ := hmev
        have ht1 : 1 ≤ t := by omega
        exact ⟨t - 1, by omega⟩
      have h := h 3 (by norm_num) (9 / 100) (1 / 100000000) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) m (by
          apply Nat.ceil_le.mpr
          have hinv : ((1 / 100000000 : ℝ)⁻¹) = 100000000 := by norm_num
          rw [hinv]
          exact hmR) (m - 2) m hev1 hmev (by
          show (1 / (((3 : ℕ) : ℝ) + 2) - (9 / 100 : ℝ) / (20 * (((3 : ℕ) : ℝ) + 2) ^ 2) - Real.sqrt (1 / 100000000 : ℝ)) * (m : ℝ) ≤ ((m - 2 : ℕ) : ℝ)
          rw [hsqrt, hcast]
          nlinarith [hmR]) (by exact_mod_cast (by omega : m - 2 ≤ m))
        (by exact le_refl _)
      have h2 : ((((3 : ℕ) : ℝ) + 1 + (9 / 100 : ℝ) / 2) / (((3 : ℕ) : ℝ) + 2) - Real.sqrt (1 / 100000000 : ℝ)) * ((m - 2 : ℕ) : ℝ) * (m : ℝ) - (((m - 2 : ℕ) : ℝ) * (((m - 2 : ℕ) : ℝ) - 1)) / 2 ≤ ((((3 : ℕ) : ℝ) + 1 + (9 / 100 : ℝ) / 2) / (((3 : ℕ) : ℝ) + 2) - Real.sqrt (1 / 100000000 : ℝ)) * (m : ℝ) * (m : ℝ) - ((m : ℝ) * ((m : ℝ) - 1)) / 2 := h
      rw [hsqrt, hcast] at h2
      ring_nf at h2
      linarith [hmR]
    exact key 100000000 (le_refl _) ⟨50000000, by norm_num⟩
  have h1 : ¬ Audit.A3465s16.claim_1 := by
    intro h
    have h := h 3 (1 / 20) (3 / 4) (1 / 4) 0 10 ⟨by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩
    dsimp [Audit.A3465s16.RightHandSide] at h
    norm_num at h
  exact iff_of_false h16 h1

end Sub.S3465s16
