import Mathlib
import Audit.A3485
import Audit.A3485s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3485s10

theorem solution : Audit.A3485.claim_10 ↔ Audit.A3485s10.claim_1 := by
  have hset : ∀ n : ℕ, Finset.Ioc 0 n = Finset.Icc 1 n := by
    intro n
    ext a
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  constructor
  · intro h n
    by_cases hn : 0 < n
    · have h1 := h n hn
      rw [hset n, Finset.card_eq_sum_ones] at h1
      exact h1
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [Finset.Icc_eq_empty (show ¬ 1 ≤ 0 by omega)]
      simp
  · intro h n hn
    have h1 := h n
    rw [hset n, Finset.card_eq_sum_ones]
    exact h1

end Sub.S3485s10
