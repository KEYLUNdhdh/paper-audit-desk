import Mathlib
import Audit.A3034
import Audit.A3034s20

set_option autoImplicit false

namespace Sub.S3034s20

open Filter

theorem solution : Audit.A3034.claim_20 ↔ Audit.A3034s20.claim_1 := by
  constructor
  · intro h
    exact absurd h Audit.A3034.refute_claim_20
  · intro hB
    have hc1 : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := by
      intro n hn
      have hre := congrArg Complex.re hn
      simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hc2 : ∀ n : ℕ, (1 : ℂ) ≠ ((1 / 2 : ℝ) : ℂ)⁻¹ + (n : ℂ) := by
      intro n hn
      have h2 : (((1 / 2 : ℝ) : ℂ))⁻¹ = 2 := by norm_num
      rw [h2] at hn
      have hre := congrArg Complex.re hn
      simp only [Complex.one_re, Complex.add_re, Complex.natCast_re, Complex.ofReal_re] at hre
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      norm_num at hre
      linarith
    obtain ⟨L, hlim, heq⟩ := hB (1 / 2) (by norm_num) (by norm_num) 1 hc1 hc2
    have hidx : ∀ (f : ℕ → ℂ) (M : ℕ),
        (∏ n ∈ Finset.Icc 1 M, f n) = ∏ i ∈ Finset.range M, f (i + 1) := by
      intro f M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ M + 1) f, ih, Finset.prod_range_succ]
    have hseq : ∀ m : ℕ,
        (∏ n ∈ Finset.Icc 1 m,
          (m : ℂ) ^ (-((1 / 2 : ℝ) : ℂ)⁻¹) * (1 + (1 : ℂ) / (n : ℂ)) *
            (1 + (((1 / 2 : ℝ) : ℂ)⁻¹ - (1 : ℂ)) / (n : ℂ))) =
        Audit.A3034.prodOne
          (fun n => (m : ℂ) ^ (-Audit.A3034.param (1 / 2)) *
            Audit.A3034.twoLin (1 / 2) 1 n) m := by
      intro m
      rw [hidx]
      unfold Audit.A3034.prodOne
      apply Finset.prod_congr rfl
      intro i _
      simp only [Audit.A3034.twoLin, Audit.A3034.linG, Audit.A3034.param]
      push_cast
      ring
    have hlimA : Filter.Tendsto
        (fun m : ℕ => Audit.A3034.prodOne
          (fun n => (m : ℂ) ^ (-Audit.A3034.param (1 / 2)) *
            Audit.A3034.twoLin (1 / 2) 1 n) m)
        Filter.atTop (nhds L) :=
      hlim.congr (fun m => hseq m)
    have hstrip : Audit.A3034.stripG (1 / 2) (1 : ℂ) := by
      norm_num [Audit.A3034.stripG]
    have hreg : Audit.A3034.regD (1 / 2) (1 : ℂ) := Audit.A3034.strip_reg hstrip
    have hmul := hlimA.const_mul (Audit.A3034.dCoef (1 / 2) 1)
    have hwrong := Audit.A3034.wrong_power_limit (show (0 : ℝ) < 1 / 2 by norm_num) (1 : ℂ)
    have hzero : Audit.A3034.dCoef (1 / 2) 1 * L = 0 :=
      tendsto_nhds_unique hmul hwrong
    have hcoef : Audit.A3034.dCoef (1 / 2) (1 : ℂ) ≠ 0 :=
      Audit.A3034.dCoef_ne (show (0 : ℝ) < 1 / 2 by norm_num) hreg
    have hL : L = 0 := (mul_eq_zero.mp hzero).resolve_left hcoef
    rw [hL, mul_zero] at heq
    have hden : ((1 / 2 : ℝ) : ℂ) ^ (-(1 : ℂ)) * Complex.Gamma 1 *
        Complex.Gamma (((1 / 2 : ℝ) : ℂ)⁻¹ - (1 : ℂ)) /
          Complex.Gamma (((1 / 2 : ℝ) : ℂ)⁻¹) =
        Audit.A3034.dgamma (1 / 2) 1 := by
      unfold Audit.A3034.dgamma Audit.A3034.param
      ring
    have hne : (1 : ℂ) / (((1 / 2 : ℝ) : ℂ) ^ (-(1 : ℂ)) * Complex.Gamma 1 *
        Complex.Gamma (((1 / 2 : ℝ) : ℂ)⁻¹ - (1 : ℂ)) /
          Complex.Gamma (((1 / 2 : ℝ) : ℂ)⁻¹)) ≠ 0 := by
      rw [hden]
      exact one_div_ne_zero (Audit.A3034.dgamma_ne (show (0 : ℝ) < 1 / 2 by norm_num) hreg)
    exact (hne heq).elim

end Sub.S3034s20
