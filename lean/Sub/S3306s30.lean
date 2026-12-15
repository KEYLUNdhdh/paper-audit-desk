import Mathlib
import Audit.A3306
import Audit.A3306s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s30

theorem solution : Audit.A3306.claim_30 ↔ Audit.A3306s30.claim_1 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro n hn hodd
      have h1 := h.1 n hodd
      have h2 : Audit.A3306.stepsL 3 0 (3 * n) = ∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n) (3 * k) : ℤ)) * ((-1 : ℤ) ^ k) := by
        have h3 : 3 * n / 3 = n := by omega
        rw [Audit.A3306.stepsL]
        rw [h3]
        simp [Finset.sum_range_succ, Nat.choose]
      rw [h2] at h1
      exact h1
    · intro n' hn'
      constructor
      · have h1 := (h.2 n' hn').1
        have h2 : Audit.A3306.stepsL 3 0 (3 * (2 * n')) = ∑ k ∈ Finset.range (2 * n' + 1), ((Nat.choose (3 * (2 * n')) (3 * k) : ℤ)) * ((-1 : ℤ) ^ k) := by
          have h3 : 3 * (2 * n') / 3 = 2 * n' := by
            omega
          rw [Audit.A3306.stepsL]
          rw [h3]
          <;> ring_nf
          <;> simp [Finset.sum_range_succ]
        rw [h2] at h1
        exact h1
      · have h1 := (h.2 n' hn').2
        have h2 : Audit.A3306.stepsL 3 0 (3 * (2 * n')) = ∑ k ∈ Finset.range (2 * n' + 1), ((Nat.choose (3 * (2 * n')) (3 * k) : ℤ)) * ((-1 : ℤ) ^ k) := by
          have h3 : 3 * (2 * n') / 3 = 2 * n' := by omega
          rw [Audit.A3306.stepsL]
          rw [h3]
          <;> ring_nf
          <;> simp [Finset.sum_range_succ]
        rw [h2] at h1
        exact h1
  · intro h
    refine ⟨?_, ?_⟩
    · intro n hodd
      have hn : 0 < n := Nat.pos_of_ne_zero (by intro hz; subst hz; contradiction)
      have h1 := h.1 n hn hodd
      have h2 : Audit.A3306.stepsL 3 0 (3 * n) = ∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n) (3 * k) : ℤ)) * ((-1 : ℤ) ^ k) := by
        have h3 : 3 * n / 3 = n := by omega
        rw [Audit.A3306.stepsL]
        rw [h3]
        <;> ring_nf
        <;> simp [Finset.sum_range_succ]
      rw [h2]
      exact h1
    · intro q hq
      have h1 := h.2 q hq
      constructor
      · have h2 : Audit.A3306.stepsL 3 0 (3 * (2 * q)) = ∑ k ∈ Finset.range (2 * q + 1), ((Nat.choose (3 * (2 * q)) (3 * k) : ℤ)) * ((-1 : ℤ) ^ k) := by
          have h3 : 3 * (2 * q) / 3 = 2 * q := by omega
          rw [Audit.A3306.stepsL]
          rw [h3]
          <;> ring_nf
          <;> simp [Finset.sum_range_succ]
        rw [h2]
        exact h1.1
      · have h2 : Audit.A3306.stepsL 3 0 (3 * (2 * q)) = ∑ k ∈ Finset.range (2 * q + 1), ((Nat.choose (3 * (2 * q)) (3 * k) : ℤ)) * ((-1 : ℤ) ^ k) := by
          have h3 : 3 * (2 * q) / 3 = 2 * q := by omega
          rw [Audit.A3306.stepsL]
          rw [h3]
          <;> ring_nf
          <;> simp [Finset.sum_range_succ]
        rw [h2]
        exact h1.2

end Sub.S3306s30
