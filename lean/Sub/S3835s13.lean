import Mathlib
import Audit.A3835
import Audit.A3835s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3835s13

lemma real_result {n m k : ℝ} (hn : 4 ≤ n) (hm : 0 ≤ m)
    (hk : k = 2 ∨ n - k = 2)
    (hbound : k * (n - k) / n ^ 2 ≤
      2 * m / (n * (m + n)) + 1 / (4 * (m + n) ^ 2)) :
    2 - 4 / n = (n - 2) * 2 / n ∧
      (n - 2) * 2 / n ≤ k * (n - k) / n ∧
      k * (n - k) / n ≤
        2 * m / (m + n) + n / (4 * (m + n) ^ 2) ∧
      2 * m / (m + n) + n / (4 * (m + n) ^ 2) =
        2 - 2 * n / (m + n) + n / (4 * (m + n) ^ 2) := by
  have hnpos : 0 < n := by linarith
  have htpos : 0 < m + n := by linarith
  have hfirst : 2 - 4 / n = (n - 2) * 2 / n := by
    field_simp [ne_of_gt hnpos]
    ring
  have hlower : (n - 2) * 2 / n ≤ k * (n - k) / n := by
    rcases hk with rfl | hk
    · field_simp [ne_of_gt hnpos]
      linarith
    · have hk' : k = n - 2 := by linarith
      rw [hk']
      field_simp [ne_of_gt hnpos]
      linarith
  have hscaled :
      k * (n - k) / n ≤
        2 * m / (m + n) + n / (4 * (m + n) ^ 2) := by
    have hh := mul_le_mul_of_nonneg_left hbound (le_of_lt hnpos)
    field_simp [ne_of_gt hnpos, ne_of_gt htpos] at hh ⊢
    nlinarith
  have hlast :
      2 * m / (m + n) + n / (4 * (m + n) ^ 2) =
        2 - 2 * n / (m + n) + n / (4 * (m + n) ^ 2) := by
    field_simp [ne_of_gt hnpos, ne_of_gt htpos]
    ring
  exact ⟨hfirst, hlower, hscaled, hlast⟩

theorem audit_a3835_claim : Audit.A3835.claim_13 := by
  intro n m k hn hm hk hnot
  unfold Audit.A3835.condition7 at hnot
  have hbound :
      k * (n - k) / n ^ 2 ≤
        2 * m / (n * (m + n)) + 1 / (4 * (m + n) ^ 2) :=
    not_lt.mp hnot
  exact real_result hn hm hk hbound

theorem audit_a3835s13_claim : Audit.A3835s13.claim_1 := by
  intro n m k hn hm hk1 hk2 hk hbound
  have hn' : (4 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hm' : (0 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Nat.zero_le m)
  have hk' :
      (k : ℝ) = 2 ∨ (n : ℝ) - (k : ℝ) = 2 := by
    exact_mod_cast hk
  have hb :
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) ^ 2 ≤
        2 * (m : ℝ) / ((n : ℝ) * ((m : ℝ) + (n : ℝ))) +
          1 / (4 * ((m : ℝ) + (n : ℝ)) ^ 2) := by
    simpa [Nat.cast_sub] using hbound
  have hr := real_result hn' hm' hk' hb
  simpa [Nat.cast_sub] using hr

theorem solution : Audit.A3835.claim_13 ↔ Audit.A3835s13.claim_1 := by
  constructor
  · intro _
    exact audit_a3835s13_claim
  · intro _
    exact audit_a3835_claim

end Sub.S3835s13
