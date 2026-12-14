import Mathlib
import Audit.A3323
import Audit.A3323s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3323s4

theorem hin (m : ℕ) :
    (∑ i ∈ Finset.Icc 2 m,
        (Nat.factorial (2 * i - 2) : ℝ) /
          ((Nat.factorial (i - 1) : ℝ) * (Nat.factorial i : ℝ) * (2 : ℝ) ^ (2 * i - 1)) *
          (3 / 4) ^ i) =
      (Finset.Icc 2 m).sum Audit.A3323s4.inner_term := by
  unfold Audit.A3323s4.inner_term
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem hC (m : ℕ) : Audit.A3323.Ct1 m = Audit.A3323s4.C_coeff m := by
  unfold Audit.A3323.Ct1 Audit.A3323s4.C_coeff
  by_cases h0 : m = 0
  · subst h0; simp
  · rw [if_neg h0]
    by_cases h1 : m = 1
    · subst h1; simp
    · rw [if_neg h1]
      have h2 : ¬ m ≤ 1 := by omega
      rw [if_neg h2, hin m]
      push_cast
      simp

theorem hsum (n : ℕ) (x : ℝ) : Audit.A3323.sumT1 n x =
    (Finset.range (n + 1)).sum
      (fun m => (-1 : ℝ) ^ m * Audit.A3323s4.C_coeff m * x ^ (2 * m + 1)) := by
  unfold Audit.A3323.sumT1
  exact Finset.sum_congr rfl (fun m _ => by rw [hC m])

theorem solution : Audit.A3323.claim_4 ↔ Audit.A3323s4.claim_1 := by
  constructor
  · intro h k x hk hx hx2
    have h1 := h k x hk hx hx2
    rw [hsum (2 * k + 1) x, hsum (2 * k) x] at h1
    have e1 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    rw [e1] at h1
    exact h1
  · intro h k x hk hx hx2
    rw [hsum (2 * k + 1) x, hsum (2 * k) x]
    have e1 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    rw [e1]
    exact h k x hk hx hx2

end Sub.S3323s4
