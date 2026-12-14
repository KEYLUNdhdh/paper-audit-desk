import Mathlib
import Audit.A3506
import Audit.A3506s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3506s17

theorem solution : Audit.A3506.claim_17 ↔ Audit.A3506s17.claim_1 := by
  constructor
  · intro h p k n hk
    have h0 : 0 ≤ p := hk.1
    have h1 : p ≤ 1 := hk.2.1
    have hmain := h p k n h0 h1
    simpa only [neg_mul] using hmain
  · intro h p k n h0 h1
    have hbase : 0 ≤ 1 - p := by linarith
    have hineq : 1 - (1 - p) ^ k ≤ Real.exp (-((1 - p) ^ k)) := by
      have h := Real.add_one_le_exp (-((1 - p) ^ k))
      have h2 : Real.exp (-((1 - p) ^ k)) + 1 ≥ 1 + (-((1 - p) ^ k)) := by linarith
      linarith
    by_cases hkn : k ≤ n
    · by_cases hk0 : k = 0
      · subst hk0
        have hpow : (1 - p) ^ 0 = 1 := pow_zero _
        have hsub : n - 0 = n := Nat.sub_zero n
        rw [hpow, hsub]
        have h1m1 : (1 : ℝ) - 1 = 0 := by ring
        rw [h1m1]
        by_cases hn0 : n = 0
        · subst hn0
          norm_num
        · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
          have h0pow : (0 : ℝ) ^ n = 0 := zero_pow (Nat.ne_of_gt hnpos)
          rw [h0pow]
          have hexp : 0 ≤ Real.exp (-((n : ℝ) * 1)) := Real.exp_nonneg _
          linarith
      · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hmain := h p k n ⟨h0, h1, hkpos, hkn⟩
        simpa only [neg_mul] using hmain
    · have hnk : n ≤ k := Nat.le_of_not_ge hkn
      have hsub : n - k = 0 := Nat.sub_eq_zero_of_le hnk
      rw [hsub]
      simp

end Sub.S3506s17
