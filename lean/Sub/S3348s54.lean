import Mathlib
import Audit.A3348
import Audit.A3348s54

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s54

theorem solution : Audit.A3348.claim_54 ↔ Audit.A3348s54.claim_1 := by
  constructor
  · intro h k a ha huni
    obtain ⟨t, ht, hinc, hdec⟩ := huni
    show ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * a i ≤
      (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one a
    have hpow2 : ∀ m : ℕ, (-1 : ℝ) ^ (2 * m) = 1 := by
      intro m
      rw [pow_mul]
      simp
    have hpow2s : ∀ m : ℕ, (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      intro m
      rw [pow_succ, hpow2 m]
      simp
    have key : ∀ m : ℕ,
        (∑ i ∈ Finset.range (2 * m), (-1 : ℝ) ^ i) = 0 ∧
          (∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i) = 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : (∑ i ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ i) = 0 := by
          have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
          rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih.1, hpow2 m, hpow2s m]
          norm_num
        have h2 : (∑ i ∈ Finset.range (2 * (m + 1) + 1), (-1 : ℝ) ^ i) = 1 := by
          have e : 2 * (m + 1) + 1 = (2 * (m + 1)) + 1 := by ring
          rw [e, Finset.sum_range_succ, h1, hpow2 (m + 1)]
          norm_num
        exact ⟨h1, h2⟩
    have hP : 0 ≤ ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i := by
      rcases Nat.even_or_odd (k + 1) with he | ho
      · obtain ⟨m, hm⟩ := he
        have e : k + 1 = 2 * m := by omega
        rw [e, (key m).1]
      · obtain ⟨m, hm⟩ := ho
        have e : k + 1 = 2 * m + 1 := by omega
        rw [e, (key m).2]
        norm_num
    apply le_of_forall_pos_le_add
    intro ε hε
    have hbpos : ∀ i, i ≤ k → 0 < a i + ε := by
      intro i hi
      linarith [ha i hi, hε]
    have hpeakb : Audit.A3348.peakS k (fun i => a i + ε) := by
      refine ⟨t, ht, ?_, ?_⟩
      · intro i hi
        show a i + ε ≤ a (i + 1) + ε
        linarith [hinc i hi]
      · intro i hi hik
        show a (i + 1) + ε ≤ a i + ε
        linarith [hdec i hi hik]
    have hle := h k (fun i => a i + ε) hbpos hpeakb
    have hbound :
        (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one (fun i => a i + ε) ≤
          (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one a + ε := by
      apply Finset.sup'_le
      intro i hi
      have hai : a i ≤ (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one a :=
        Finset.le_sup' a hi
      show a i + ε ≤
        (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one a + ε
      linarith [hai]
    have hsum :
        (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (a i + ε)) =
          (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * a i) +
            (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i) * ε := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_add]
    rw [hsum] at hle
    have hPε : 0 ≤ (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i) * ε :=
      mul_nonneg hP hε.le
    linarith [hle, hbound, hPε]
  · intro h k a ha huni
    obtain ⟨t, ht, hinc, hdec⟩ := huni
    exact h k a (fun i hi => (ha i hi).le) ⟨t, ht, hinc, hdec⟩

end Sub.S3348s54
