import Mathlib
import Audit.A3539
import Audit.A3539s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3539s6

theorem solution : Audit.A3539.claim_6 ↔ Audit.A3539s6.claim_1 := by
  constructor
  · intro h6 p a k _hp ha hk hp2 hodda
    subst hp2
    have hAcast : (a.natAbs : ℤ) = a := by omega
    have hAge : 2 ≤ a.natAbs := by omega
    have hAodd : Odd a.natAbs := by
      obtain ⟨t, ht⟩ := hodda
      apply Nat.odd_iff.mpr
      omega
    have hsub : ∀ m : ℕ, (a ^ m - 1).natAbs = a.natAbs ^ m - 1 := by
      intro m
      have hpos : 0 < a.natAbs ^ m := pow_pos (by omega) m
      have hcast : ((a.natAbs ^ m - 1 : ℕ) : ℤ) = a ^ m - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ a.natAbs ^ m), Nat.cast_pow, hAcast, Nat.cast_one]
      rw [← hcast]
      simp
    have hm1 : (a - 1).natAbs = a.natAbs - 1 := by
      have htmp := hsub 1
      simpa using htmp
    have happ := h6 a.natAbs k hAge (by omega) hAodd
    refine ⟨?_, ?_⟩
    · intro hkodd
      have hoddEq := happ.1 hkodd
      show (a ^ k - 1).natAbs.factorization 2 = (a - 1).natAbs.factorization 2
      rw [hsub k, hm1]
      exact hoddEq
    · intro hkeven
      have hevenEq := happ.2 hkeven
      show (a ^ k - 1).natAbs.factorization 2 =
        (a ^ 2 - 1).natAbs.factorization 2 + k.factorization 2 - 1
      rw [hsub k, hsub 2]
      omega
  · intro h1s a k ha hk hodd
    have haodd_int : Odd (a : ℤ) := by
      obtain ⟨t, ht⟩ := hodd
      refine ⟨(t : ℤ), ?_⟩
      omega
    have he_pow : ∀ m : ℕ, (((a : ℤ) ^ m - 1).natAbs) = a ^ m - 1 := by
      intro m
      have hpos : 0 < a ^ m := pow_pos (by omega) m
      have hcast : ((a ^ m - 1 : ℕ) : ℤ) = (a : ℤ) ^ m - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ a ^ m), Nat.cast_pow, Nat.cast_one]
      rw [← hcast]
      simp
    have hm1 : (((a : ℤ) - 1).natAbs) = a - 1 := by
      have htmp := he_pow 1
      simpa using htmp
    have happ := h1s 2 (a : ℤ) k Nat.prime_two (by exact_mod_cast ha) (by omega) rfl haodd_int
    refine ⟨?_, ?_⟩
    · intro hkodd
      have hoddEq : (((a : ℤ) ^ k - 1).natAbs).factorization 2 =
          (((a : ℤ) - 1).natAbs).factorization 2 := happ.1 hkodd
      rw [he_pow k, hm1] at hoddEq
      exact hoddEq
    · intro hkeven
      have hevenEq : (((a : ℤ) ^ k - 1).natAbs).factorization 2 =
          (((a : ℤ) ^ 2 - 1).natAbs).factorization 2 + k.factorization 2 - 1 := happ.2 hkeven
      rw [he_pow k, he_pow 2] at hevenEq
      obtain ⟨t, ht⟩ := hkeven
      have htne : t ≠ 0 := by omega
      have hkeq : k = 2 * t := by omega
      have hfacteq : k.factorization 2 = 1 + t.factorization 2 := by
        rw [hkeq, Nat.factorization_mul (by norm_num) htne, Finsupp.add_apply,
          Nat.Prime.factorization Nat.prime_two]
        simp
      omega

end Sub.S3539s6
