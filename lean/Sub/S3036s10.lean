import Mathlib
import Audit.A3036
import Audit.A3036s10

set_option autoImplicit false

namespace Sub.S3036s10

theorem solution : Audit.A3036.claim_10 ↔ Audit.A3036s10.claim_1 := by
  constructor
  · intro _h
    have key : ∀ (n : ℕ) (a b : ℚ),
        (∑ i ∈ Finset.range n, (a + (((3 : ℚ) ^ i - 1) / 2) * b)) =
          (((3 : ℚ) ^ n - 1) / 4) * b + (n : ℚ) * (a - b / 2) := by
      intro n a b
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        rw [pow_succ]
        ring
    intro n _hn N0 E0
    constructor
    · intro i
      rfl
    · refine ⟨∑ i ∈ Finset.range n, Audit.A3036s10.Nseq (N0 : ℚ) (E0 : ℚ) i, rfl, ?_⟩
      have hsum : (∑ i ∈ Finset.range n, Audit.A3036s10.Nseq (N0 : ℚ) (E0 : ℚ) i) =
          ∑ i ∈ Finset.range n, ((N0 : ℚ) + (((3 : ℚ) ^ i - 1) / 2) * (E0 : ℚ)) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rfl
      rw [hsum, key n (N0 : ℚ) (E0 : ℚ)]
  · intro h N0 E0 n
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      obtain ⟨_h1, κ, hκ1, hκ2⟩ := h n hn 0 1
      have hsumq : (∑ i ∈ Finset.range n,
            Audit.A3036s10.Nseq ((0 : ℕ) : ℚ) ((1 : ℕ) : ℚ) i) =
          ∑ i ∈ Finset.range n, (((3 : ℚ) ^ i - 1) / 2) := by
        apply Finset.sum_congr rfl
        intro i _hi
        simp [Audit.A3036s10.Nseq]
      rw [hsumq] at hκ1
      have hEqQ : (∑ i ∈ Finset.range n, (((3 : ℚ) ^ i - 1) / 2)) =
          (((3 : ℚ) ^ n - 1) / 4) * ((1 : ℕ) : ℚ) +
            (n : ℚ) * (((0 : ℕ) : ℚ) - ((1 : ℕ) : ℚ) / 2) := hκ1.symm.trans hκ2
      have hEqR := congrArg (fun q : ℚ => (q : ℝ)) hEqQ
      push_cast at hEqR
      have hcoef : (∑ i ∈ Finset.range n, (((3 : ℝ) ^ i - 1) / 2)) =
          ((3 : ℝ) ^ n - 1) / 4 - (n : ℝ) / 2 := by
        linarith [hEqR]
      have hsum : (∑ i ∈ Finset.range n, (N0 + (((3 : ℝ) ^ i - 1) / 2) * E0)) =
          (n : ℝ) * N0 + (∑ i ∈ Finset.range n, (((3 : ℝ) ^ i - 1) / 2)) * E0 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum, hcoef]
      ring

end Sub.S3036s10
