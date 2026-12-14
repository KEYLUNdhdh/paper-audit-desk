import Mathlib
import Audit.A3506
import Audit.A3506s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3506s11

theorem solution : Audit.A3506.claim_11 ↔ Audit.A3506s11.claim_1 := by
  constructor
  · intro h d p pi hd hp0 hp1 hpi0 hpi1 heq
    have h' := h p pi d hpi0.le hpi1.le heq
    have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [ge_iff_le, div_le_iff₀ hd']
    rw [mul_comm]
    exact h'
  · intro h p pi d hpi0 hpi1 heq
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · subst hd0
      have h2 : (1 : ℝ) = 1 - p := by simpa using heq
      have hp : p = 0 := by linarith
      rw [hp]
      simp
    · have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
      have hd0' : d ≠ 0 := by omega
      rcases eq_or_lt_of_le hpi0 with h0 | hpos
      · subst h0
        have h2 : (1 : ℝ) = 1 - p := by simpa using heq
        have hp : p = 0 := by linarith
        rw [hp]
        simp
      · rcases eq_or_lt_of_le hpi1 with h1 | hlt
        · subst h1
          rw [sub_self, zero_pow hd0'] at heq
          have hp : p = 1 := by linarith
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
          rw [hp, mul_one]
          exact hd1
        · have h1pi0 : (0 : ℝ) < 1 - pi := by linarith
          have h1pi1 : (1 : ℝ) - pi < 1 := by linarith
          have hpow0 : (0 : ℝ) < (1 - pi) ^ d := pow_pos h1pi0 d
          have hpow1 : (1 - pi) ^ d < 1 := pow_lt_one₀ h1pi0.le h1pi1 hd0'
          rw [heq] at hpow0 hpow1
          have hp0 : 0 < p := by linarith
          have hp1 : p < 1 := by linarith
          have h' := h d p pi hdpos hp0 hp1 hpos hlt heq
          rw [ge_iff_le, div_le_iff₀ hd'] at h'
          rw [mul_comm]
          exact h'

end Sub.S3506s11
