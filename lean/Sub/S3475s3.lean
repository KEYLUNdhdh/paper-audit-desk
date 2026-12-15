import Mathlib
import Audit.A3475
import Audit.A3475s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3475s3

theorem solution : Audit.A3475.claim_3 ↔ Audit.A3475s3.claim_1 := by
  constructor
  · intro h m k p hp hm hk hmk hpm
    have hp3 : p = 3 := by
      have hdvd : p ∣ 3 ^ m := by
        have hd : p ∣ p ^ m := dvd_pow_self p (by omega)
        rwa [hpm] at hd
      have hd3 : p ∣ 3 := hp.dvd_of_dvd_pow hdvd
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd3
    subst hp3
    subst hmk
    intro K hF hFin hDec hcard a1 a2 a3 ha1 ha2 ha3 hsum
    have hcube : ∀ a : K, a = 0 ∨ a = 1 ∨ a = -1 → a ^ 3 = a := by
      intro a ha
      rcases ha with rfl | rfl | rfl
      · ring
      · ring
      · ring
    exact h k hk K hcard a1 a2 a3 (hcube a1 ha1) (hcube a2 ha2) (hcube a3 ha3) hsum
  · intro h k hk F hF hFin hDec hcard a1 a2 a3 ha1 ha2 ha3 hsum
    have hroot : ∀ a : F, a ^ 3 = a → a = 0 ∨ a = 1 ∨ a = -1 := by
      intro a haa
      have h0 : a * (a - 1) * (a + 1) = 0 := by
        have hsub : a ^ 3 - a = 0 := sub_eq_zero.mpr haa
        calc a * (a - 1) * (a + 1) = a ^ 3 - a := by ring
          _ = 0 := hsub
      rcases mul_eq_zero.mp h0 with h1 | h2
      · rcases mul_eq_zero.mp h1 with h3 | h4
        · exact Or.inl h3
        · exact Or.inr (Or.inl (sub_eq_zero.mp h4))
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h2))
    exact h (3 * k) k 3 Nat.prime_three (by omega) hk rfl rfl F hcard a1 a2 a3
      (hroot a1 ha1) (hroot a2 ha2) (hroot a3 ha3) hsum

end Sub.S3475s3
