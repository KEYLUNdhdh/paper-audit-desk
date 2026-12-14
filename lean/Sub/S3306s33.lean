import Mathlib
import Audit.A3306
import Audit.A3306s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s33

theorem solution : Audit.A3306.claim_33 ↔ Audit.A3306s33.claim_1 := by
  have key : ∀ n : ℕ, -Audit.A3306.stepsL 3 1 (3 * n) =
      ∑ k ∈ Finset.range n, (Nat.choose (3 * n) (3 * k + 1) : ℤ) * (-1 : ℤ) ^ (k + 1) := by
    intro n
    have hdiv : 3 * n / 3 = n := by omega
    have hz : Nat.choose (3 * n) (3 * n + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    unfold Audit.A3306.stepsL
    rw [hdiv, Finset.sum_range_succ]
    simp only [hz, Nat.cast_zero, zero_mul, add_zero]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ]
    ring
  have odd_eq : ∀ q : ℕ,
      (-1 : ℤ) ^ (((2 * q + 1) + 1) / 2) * (3 : ℤ) ^ ((3 * (2 * q + 1) - 1) / 2) =
        -3 * (-27 : ℤ) ^ q := by
    intro q
    have e1 : ((2 * q + 1) + 1) / 2 = q + 1 := by omega
    have e2 : (3 * (2 * q + 1) - 1) / 2 = 3 * q + 1 := by omega
    have h27 : (3 : ℤ) ^ (3 * q + 1) = 3 * 27 ^ q := by
      rw [pow_succ, pow_mul, show ((3 : ℤ) ^ 3) = 27 by norm_num]
      ring
    have hneg : (-27 : ℤ) ^ q = (-1 : ℤ) ^ q * 27 ^ q := by
      rw [show (-27 : ℤ) = (-1) * 27 by norm_num, mul_pow]
    rw [e1, e2, h27, hneg, pow_succ (-1 : ℤ) q]
    ring
  have even_eq : ∀ q : ℕ,
      (-1 : ℤ) ^ ((2 * (q + 1)) / 2) * (3 : ℤ) ^ (3 * (2 * (q + 1)) / 2 - 1) =
        -9 * (-27 : ℤ) ^ q := by
    intro q
    have e1 : (2 * (q + 1)) / 2 = q + 1 := by omega
    have e2 : 3 * (2 * (q + 1)) / 2 - 1 = 3 * q + 2 := by omega
    have h9 : (3 : ℤ) ^ (3 * q + 2) = 9 * 27 ^ q := by
      rw [pow_succ (3 : ℤ) (3 * q + 1), pow_succ (3 : ℤ) (3 * q), pow_mul,
        show ((3 : ℤ) ^ 3) = 27 by norm_num]
      ring
    have hneg : (-27 : ℤ) ^ q = (-1 : ℤ) ^ q * 27 ^ q := by
      rw [show (-27 : ℤ) = (-1) * 27 by norm_num, mul_pow]
    rw [e1, e2, h9, hneg, pow_succ (-1 : ℤ) q]
    ring
  constructor
  · intro h n hn
    refine ⟨?_, ?_⟩
    · intro hodd
      obtain ⟨q, rfl⟩ := hodd
      rw [← key (2 * q + 1), odd_eq q]
      exact (h q).1
    · intro heven
      obtain ⟨m, rfl⟩ := heven
      have hn_eq : m + m = 2 * (m - 1 + 1) := by omega
      rw [hn_eq, ← key (2 * (m - 1 + 1)), even_eq (m - 1)]
      exact (h (m - 1)).2
  · intro h q
    constructor
    · have hodd : Odd (2 * q + 1) := ⟨q, rfl⟩
      have h1 := (h (2 * q + 1) (by omega)).1 hodd
      rw [key (2 * q + 1), h1, odd_eq q]
    · have heven : Even (2 * (q + 1)) := ⟨q + 1, by ring⟩
      have h2 := (h (2 * (q + 1)) (by omega)).2 heven
      rw [key (2 * (q + 1)), h2, even_eq q]

end Sub.S3306s33
