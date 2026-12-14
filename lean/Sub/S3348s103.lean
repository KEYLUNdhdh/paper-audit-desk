import Mathlib
import Audit.A3348
import Audit.A3348s103

set_option autoImplicit false

namespace Sub.S3348s103

theorem solution : Audit.A3348.claim_103 ↔ Audit.A3348s103.claim_1 := by
  constructor
  · intro h a k p hp
    have hp' : p.Prime := hp.1
    have ha : 1 ≤ a := hp.2.1
    have hk : 1 ≤ k := hp.2.2
    have h1 := h p a k hp' ha hk
    have key : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (Nat.choose a j : ℤ)
        = (-1 : ℤ) ^ m * (Nat.choose (a - 1) m : ℤ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        cases a with
        | zero => omega
        | succ a =>
          rw [Nat.choose_succ_succ a m]
          push_cast
          ring
    simp only [Audit.A3348.rBlockS, Audit.A3348.rTermS, Audit.A3348s103.binom,
      Audit.A3348s103.residue] at *
    rw [key (k / p)] at h1
    linarith [h1]
  · intro h p a k hp ha hk
    have h1 := h a k p ⟨hp, ha, hk⟩
    have key : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (Nat.choose a j : ℤ)
        = (-1 : ℤ) ^ m * (Nat.choose (a - 1) m : ℤ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        cases a with
        | zero => omega
        | succ a =>
          rw [Nat.choose_succ_succ a m]
          push_cast
          ring
    simp only [Audit.A3348.rBlockS, Audit.A3348.rTermS, Audit.A3348s103.binom,
      Audit.A3348s103.residue] at *
    rw [key (k / p)]
    linarith [h1]

end Sub.S3348s103
