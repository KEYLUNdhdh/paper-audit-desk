import Mathlib
import Audit.A3319
import Audit.A3319s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3319s9

theorem solution : Audit.A3319.claim_9 ↔ Audit.A3319s9.claim_1 := by
  have key : ∀ x : ℝ, 0 ≤ x → (⌈x⌉₊ : ℤ) = ⌈x⌉ := by
    intro x hx
    have h1 : (0 : ℤ) ≤ ⌈x⌉ := Int.ceil_nonneg hx
    have h2 : (⌈x⌉.toNat : ℤ) = ⌈x⌉ := Int.toNat_of_nonneg h1
    have h3 : ⌈x⌉₊ = ⌈x⌉.toNat := rfl
    rw [h3]
    exact h2
  constructor
  · intro h n hn
    have hx1 : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) / 2 := by positivity
    have hx2 : (0 : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    have h' := h n
    have hcast :
        ((⌈(n : ℝ) ^ ((1 : ℝ) / 3) / 2⌉₊ * ⌈2 * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℕ) : ℤ)
          = ⌈(n : ℝ) ^ (1 / 3 : ℝ) / 2⌉ * ⌈(2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)⌉ := by
      rw [Nat.cast_mul, key _ hx1, key _ hx2]
    have hle : (n : ℤ) ≤
        ((⌈(n : ℝ) ^ ((1 : ℝ) / 3) / 2⌉₊ * ⌈2 * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℕ) : ℤ) := by
      exact_mod_cast h'
    rw [hcast] at hle
    exact hle
  · intro h n
    by_cases hn : n = 0
    · subst hn
      exact Nat.zero_le _
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hx1 : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) / 2 := by positivity
      have hx2 : (0 : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      have h' := h n hn1
      have hcast :
          ((⌈(n : ℝ) ^ ((1 : ℝ) / 3) / 2⌉₊ * ⌈2 * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℕ) : ℤ)
            = ⌈(n : ℝ) ^ (1 / 3 : ℝ) / 2⌉ * ⌈(2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)⌉ := by
        rw [Nat.cast_mul, key _ hx1, key _ hx2]
      have hle : (n : ℤ) ≤
          ((⌈(n : ℝ) ^ ((1 : ℝ) / 3) / 2⌉₊ * ⌈2 * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℕ) : ℤ) := by
        rw [hcast]
        exact h'
      exact_mod_cast hle

end Sub.S3319s9
