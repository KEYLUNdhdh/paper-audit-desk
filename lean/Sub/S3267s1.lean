import Mathlib
import Audit.A3267
import Audit.A3267s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3267s1

theorem solution : Audit.A3267.claim_1 ↔ Audit.A3267s1.claim_1 := by
  constructor
  · intro h N p hp g hgp k hk0 hkp hgk
    have hdvd : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one hgp
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h1
    · exfalso
      have hg1 : g = 1 := orderOf_eq_one_iff.mp h1
      rw [hg1, one_pow] at hgk
      exact hgk rfl
    · exact h N p hp g h1
  · intro h N p hp g hg
    have hpow : g ^ p = 1 := by
      rw [← hg]
      exact pow_orderOf_eq_one g
    have hg1 : g ≠ 1 := by
      intro h1
      have ho : orderOf g = 1 := by
        rw [h1]
        exact orderOf_one
      rw [ho] at hg
      exact hp.ne_one hg.symm
    exact h N p hp g hpow 1 Nat.one_pos hp.one_lt (by rw [pow_one]; exact hg1)

end Sub.S3267s1
