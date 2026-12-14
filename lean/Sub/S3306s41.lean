import Mathlib
import Audit.A3306
import Audit.A3306s41

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s41

theorem solution : Audit.A3306.claim_41 ↔ Audit.A3306s41.claim_1 := by
  unfold Audit.A3306.claim_41 Audit.A3306s41.claim_1
  have hz : ∀ k : ℕ, ((-1 : ℚ) ^ ((k : ℤ) - 1)) = -((-1 : ℚ) ^ k) := by
    intro k
    cases k with
    | zero => norm_num
    | succ k =>
      have he : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; ring
      rw [he, zpow_natCast, pow_succ]
      ring
  have key : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n + 2) (3 * k + 2) : ℚ) * ((-1 : ℚ) ^ ((k : ℤ) - 1)) * 8) = ((-8 * Audit.A3306.stepsL 3 2 (3 * n + 2) : ℤ) : ℚ) := by
    intro n
    have hd : (3 * n + 2) / 3 + 1 = n + 1 := by omega
    unfold Audit.A3306.stepsL
    rw [hd]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hz k]
    push_cast
    ring
  have hrhsOdd : ∀ q : ℕ, ((-1 : ℚ) ^ ((((2 * q + 1 : ℕ) : ℤ) + 1) / 2)) * 8 * ((3 : ℚ) ^ (((3 * ((2 * q + 1 : ℕ) : ℤ) + 1) / 2))) = ((-72 * (-27 : ℤ) ^ q : ℤ) : ℚ) := by
    intro q
    have he1 : ((((2 * q + 1 : ℕ) : ℤ) + 1) / 2) = ((q + 1 : ℕ) : ℤ) := by push_cast; omega
    have he2 : ((3 * ((2 * q + 1 : ℕ) : ℤ) + 1) / 2) = ((3 * q + 2 : ℕ) : ℤ) := by push_cast; omega
    rw [he1, he2, zpow_natCast, zpow_natCast]
    push_cast
    have e1 : ((-1 : ℚ) ^ (q + 1)) = -((-1 : ℚ) ^ q) := by rw [pow_succ]; ring
    have e2 : (3 : ℚ) ^ (3 * q + 2) = 9 * 27 ^ q := by rw [pow_add, pow_mul]; ring_nf
    have e3 : ((-27 : ℚ) ^ q) = ((-1 : ℚ) ^ q) * (27 ^ q) := by rw [← mul_pow]; norm_num
    rw [e1, e2, e3]
    ring
  have hrhsEven : ∀ q : ℕ, ((-1 : ℚ) ^ (((2 * q : ℕ) : ℤ) / 2)) * 8 * ((3 : ℚ) ^ (((3 * ((2 * q : ℕ) : ℤ)) / 2))) = ((8 * (-27 : ℤ) ^ q : ℤ) : ℚ) := by
    intro q
    have he1 : (((2 * q : ℕ) : ℤ) / 2) = ((q : ℕ) : ℤ) := by push_cast; omega
    have he2 : ((3 * ((2 * q : ℕ) : ℤ)) / 2) = ((3 * q : ℕ) : ℤ) := by push_cast; omega
    rw [he1, he2, zpow_natCast, zpow_natCast]
    push_cast
    have e2 : (3 : ℚ) ^ (3 * q) = 27 ^ q := by rw [pow_mul]; norm_num
    have e3 : ((-27 : ℚ) ^ q) = ((-1 : ℚ) ^ q) * (27 ^ q) := by rw [← mul_pow]; norm_num
    rw [e2, e3]
    ring
  constructor
  · intro h n
    refine ⟨?_, ?_⟩
    · intro hn
      obtain ⟨q, rfl⟩ := hn
      rw [key, hrhsOdd]
      have h1 := (h q).1
      rw [h1]
    · intro hn
      obtain ⟨q, hq⟩ := hn
      have hn2 : n = 2 * q := by omega
      subst hn2
      rw [key, hrhsEven]
      have h2 := (h q).2
      rw [h2]
  · intro h q
    refine ⟨?_, ?_⟩
    · have hodd := (h (2 * q + 1)).1 ⟨q, rfl⟩
      rw [key, hrhsOdd] at hodd
      exact_mod_cast hodd
    · have heven := (h (2 * q)).2 ⟨q, by ring⟩
      rw [key, hrhsEven] at heven
      exact_mod_cast heven

end Sub.S3306s41
