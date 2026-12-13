import Mathlib
import Audit.A2708
import Audit.A2708s21

set_option autoImplicit false

namespace Sub.S2708s21

theorem solution : Audit.A2708.claim_21 ↔ Audit.A2708s21.claim_1 := by
  have core1 : ∀ (ell : ℕ), 2 ≤ ell → ∀ (alpha aa x y : ℝ),
      0 < alpha → alpha ≤ aa → 0 < x → 0 < y →
      2 * aa * x / y ≤ (⌈(4 / alpha ^ (ell - 1)) * (x / y)⌉₊ : ℝ) * aa ^ ell / 2 := by
    intro ell hell alpha aa x y halpha hle hx hy
    have hane : alpha ≠ 0 := ne_of_gt halpha
    have hyne : y ≠ 0 := ne_of_gt hy
    have haa : 0 < aa := lt_of_lt_of_le halpha hle
    have ht : 0 < x / y := div_pos hx hy
    have hceil : (4 / alpha ^ (ell - 1)) * (x / y) ≤
        (⌈(4 / alpha ^ (ell - 1)) * (x / y)⌉₊ : ℝ) := Nat.le_ceil _
    have hratio : (1 : ℝ) ≤ (aa / alpha) ^ (ell - 1) := by
      apply one_le_pow₀
      rw [le_div_iff₀ halpha]
      linarith
    have hpow : aa ^ ell = aa ^ (ell - 1) * aa := by
      rw [← pow_succ]
      congr 1
      omega
    have heq : ((4 / alpha ^ (ell - 1)) * (x / y)) * aa ^ ell / 2 =
        (2 * aa * (x / y)) * ((aa / alpha) ^ (ell - 1)) := by
      rw [hpow, div_pow]
      field_simp [pow_ne_zero _ hane]
      ring
    have hstep : 2 * aa * x / y ≤ (2 * aa * (x / y)) * ((aa / alpha) ^ (ell - 1)) := by
      have hnonneg : (0 : ℝ) ≤ 2 * aa * (x / y) := by positivity
      calc 2 * aa * x / y = 2 * aa * (x / y) := by ring
        _ = (2 * aa * (x / y)) * 1 := by ring
        _ ≤ (2 * aa * (x / y)) * ((aa / alpha) ^ (ell - 1)) :=
            mul_le_mul_of_nonneg_left hratio hnonneg
    calc 2 * aa * x / y ≤ (2 * aa * (x / y)) * ((aa / alpha) ^ (ell - 1)) := hstep
      _ = ((4 / alpha ^ (ell - 1)) * (x / y)) * aa ^ ell / 2 := heq.symm
      _ = ((4 / alpha ^ (ell - 1)) * (x / y)) * (aa ^ ell / 2) := by ring
      _ ≤ (⌈(4 / alpha ^ (ell - 1)) * (x / y)⌉₊ : ℝ) * (aa ^ ell / 2) :=
          mul_le_mul_of_nonneg_right hceil (by positivity)
      _ = (⌈(4 / alpha ^ (ell - 1)) * (x / y)⌉₊ : ℝ) * aa ^ ell / 2 := by ring
  have core2 : ∀ (n k ell Delta : ℕ) (alpha alphat mu : ℝ),
      2 ≤ ell → 0 < alpha → alpha ≤ 1 → alpha ≤ alphat → alphat ≤ 1 → 1 ≤ k →
      (k : ℝ) ≤ alpha / 16 * (n : ℝ) / Real.log (n : ℝ) →
      (Delta : ℝ) = (Nat.ceil (4 / alpha ^ (ell - 1) * (n : ℝ) / (k : ℝ)) : ℝ) →
      mu = (Delta : ℝ) * alphat ^ ell / 2 →
      mu ≥ 2 * alphat * (n : ℝ) / (k : ℝ) := by
    intro n k ell Delta alpha alphat mu hell halpha ha1 hle ha1t hk1 hkbound hDelta hmu
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hnne : n ≠ 0 := by
      intro hn0
      subst hn0
      simp [Real.log_zero] at hkbound
      linarith
    have hnpos : (0 : ℝ) < n := by
      exact_mod_cast Nat.pos_of_ne_zero hnne
    have hane : alpha ≠ 0 := ne_of_gt halpha
    have hat : 0 < alphat := lt_of_lt_of_le halpha hle
    have ht : 0 < (n : ℝ) / (k : ℝ) := div_pos hnpos hkpos
    have hceil : 4 / alpha ^ (ell - 1) * (n : ℝ) / (k : ℝ) ≤ (Delta : ℝ) := by
      rw [hDelta]
      exact Nat.le_ceil _
    have hratio : (1 : ℝ) ≤ (alphat / alpha) ^ (ell - 1) := by
      apply one_le_pow₀
      rw [le_div_iff₀ halpha]
      linarith
    have hpow : alphat ^ ell = alphat ^ (ell - 1) * alphat := by
      rw [← pow_succ]
      congr 1
      omega
    have heq : (4 / alpha ^ (ell - 1) * (n : ℝ) / (k : ℝ)) * alphat ^ ell / 2 =
        (2 * alphat * ((n : ℝ) / (k : ℝ))) * ((alphat / alpha) ^ (ell - 1)) := by
      rw [hpow, div_pow]
      field_simp [pow_ne_zero _ hane]
      ring
    calc mu = (Delta : ℝ) * alphat ^ ell / 2 := hmu
      _ = (Delta : ℝ) * (alphat ^ ell / 2) := by ring
      _ ≥ (4 / alpha ^ (ell - 1) * (n : ℝ) / (k : ℝ)) * (alphat ^ ell / 2) :=
          mul_le_mul_of_nonneg_right hceil (by positivity)
      _ = (4 / alpha ^ (ell - 1) * (n : ℝ) / (k : ℝ)) * alphat ^ ell / 2 := by ring
      _ = (2 * alphat * ((n : ℝ) / (k : ℝ))) * ((alphat / alpha) ^ (ell - 1)) := heq
      _ ≥ 2 * alphat * ((n : ℝ) / (k : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hratio
      _ = 2 * alphat * (n : ℝ) / (k : ℝ) := by ring
  constructor
  · intro _
    exact core2
  · intro _
    exact core1

end Sub.S2708s21
