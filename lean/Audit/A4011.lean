import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Order.Floor

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4011

open Filter
open scoped Topology

def claim_17 : Prop :=
  ∃ e : ℕ → ℝ, Tendsto (fun n : ℕ => e n / n) atTop (𝓝 0) ∧
    ∀ n, (Nat.lcmUpto n : ℝ) = Real.exp ((n : ℝ) + e n)

theorem prove_claim_17 : claim_17 := by
  refine ⟨fun n => Real.log (Nat.lcmUpto n) - n, ?_, ?_⟩
  · have h := Nat.tendsto_log_lcmUpto_div_atTop.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    simp only [sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [sub_div, div_self (by exact_mod_cast hn.ne')]
  · intro n
    rw [add_comm, sub_add_cancel, Real.exp_log (by exact_mod_cast Nat.lcmUpto_pos n)]

noncomputable def realZetaNat (n : ℕ) : ℝ := (riemannZeta (n : ℂ)).re

noncomputable def evenZetaCoefficient (j : ℕ) : ℚ :=
  (-1 : ℚ) ^ (j + 1) * 2 ^ (2 * j - 1) * bernoulli (2 * j) / (2 * j).factorial

theorem realZetaNat_even {j : ℕ} (hj : j ≠ 0) :
    realZetaNat (2 * j) = (evenZetaCoefficient j : ℝ) * Real.pi ^ (2 * j) := by
  have h : riemannZeta ((2 * j : ℕ) : ℂ) =
      (((evenZetaCoefficient j : ℝ) * Real.pi ^ (2 * j) : ℝ) : ℂ) := by
    rw [Nat.cast_mul, Nat.cast_two, riemannZeta_two_mul_nat hj]
    push_cast [evenZetaCoefficient]
    ring
  exact congrArg Complex.re h

theorem evenZetaCoefficient_ne_zero {j : ℕ} (hj : j ≠ 0) :
    evenZetaCoefficient j ≠ 0 := by
  intro h
  have hz : 0 < realZetaNat (2 * j) := by
    unfold realZetaNat
    rw [← Complex.ofReal_natCast]
    exact riemannZeta_re_pos_of_one_lt (by exact_mod_cast (show 1 < 2 * j by omega))
  simp [realZetaNat_even hj, h] at hz

noncomputable def zetaDimension (a : ℕ) :=
  Module.finrank ℚ (Submodule.span ℚ (insert 1 (realZetaNat '' Set.Icc 2 a)))

def claim_6 : Prop :=
  Transcendental ℚ Real.pi → ∀ a : ℕ, (a : ℝ) / 2 ≤ (zetaDimension a : ℝ)

theorem transcendental_powers_independent (x : ℝ) (h : Transcendental ℚ x) :
    LinearIndependent ℚ (fun i : ℕ => x ^ i) := by
  have H := (Polynomial.basisMonomials ℚ).linearIndependent.map' (Polynomial.aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp h))
  simpa [Function.comp_def, Polynomial.aeval_monomial] using H

theorem prove_claim_6 : claim_6 := by
  classical
  intro h a
  let V := Submodule.span ℚ (insert 1 (realZetaNat '' Set.Icc 2 a))
  let m := a / 2 + 1
  let e : Fin m → ℕ := fun i => 2 * i.val
  have he : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    change 2 * i.val = 2 * j.val at hij
    omega
  let d : Fin m → ℚ := fun i => if i.val = 0 then 1 else evenZetaCoefficient i.val
  have hd : ∀ i, d i ≠ 0 := by
    intro i
    dsimp [d]
    split_ifs with hi
    · norm_num
    · exact evenZetaCoefficient_ne_zero hi
  let v : Fin m → ℝ := fun i => if i.val = 0 then 1 else realZetaNat (2 * i.val)
  have vEq (i : Fin m) : ((Units.mk0 (d i) (hd i)) : ℚˣ) • (Real.pi ^ e i) = v i := by
    by_cases hi : i.val = 0
    · simp only [d, e, v, ite_eq_left hi, hi, Nat.mul_zero, pow_zero,
        Units.smul_def, Units.val_mk0, one_smul]
    · simp only [d, e, v, ite_eq_right hi, Units.smul_def, Units.val_mk0,
        Algebra.smul_def, realZetaNat_even hi]
      rfl
  have lv : LinearIndependent ℚ v := by
    have hl := ((transcendental_powers_independent _ h).comp e he).units_smul
      (fun i : Fin m => Units.mk0 (d i) (hd i))
    exact (show (fun i : Fin m => Units.mk0 (d i) (hd i) • Real.pi ^ e i) = v from
      funext vEq) ▸ hl
  have vmem (i : Fin m) : v i ∈ V := by
    by_cases hi : i.val = 0
    · exact Submodule.subset_span (by rw [show v i = 1 from ite_eq_left hi]; exact Set.mem_insert _ _)
    · apply Submodule.subset_span
      simp only [v, hi, ite_false, Set.mem_insert_iff, Set.mem_image]
      right
      refine ⟨2 * i.val, ?_, rfl⟩
      have hi' := i.isLt
      change i.val < a / 2 + 1 at hi'
      exact ⟨by omega, by omega⟩
  have : Module.Finite ℚ V :=
    Module.Finite.span_of_finite ℚ ((Set.finite_Icc 2 a).image realZetaNat |>.insert 1)
  have hm : m ≤ zetaDimension a := by
    simpa [V, zetaDimension] using (lv.codRestrict V vmem).fintype_card_le_finrank
  have hm' : a ≤ 2 * m := by dsimp [m]; omega
  have hreal : (a : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm'
  have heuler : (m : ℝ) ≤ (zetaDimension a : ℝ) := by exact_mod_cast hm
  linarith

open Real

noncomputable def rivoalF (a r : ℝ) : ℝ :=
  (a - 2 * r) * log 2 + (r * a + a - r) * log (r * a + a - r)
    - (r * a + r) * log (r * a + r) - (a - 2 * r) * log (a - 2 * r)

noncomputable def rivoalG (a r : ℝ) : ℝ :=
  a + (a - 2 * r) * log 2 + (2 * r + 1) * log (2 * r + 1)

def claim_15 : Prop :=
  ∃ (C₁ C₂ C₃ : ℝ) (A R : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
    ∀ (a r : ℕ), A ≤ a → R ≤ r → 2 * r < a →
      |rivoalF a r - (a : ℝ) * log r| ≤ C₁ * a + C₂ * r * log r ∧
      |rivoalG a r - (1 + log 2) * a| ≤ C₃ * r * log r

theorem rivoal_growth_bounds (a r : ℝ) (ha : 2 * r < a) (hr : 2 ≤ r) :
    |rivoalF a r - a * log r| ≤ 6 * a + 2 * r * log r ∧
    |rivoalG a r - (1 + log 2) * a| ≤ 9 * r * log r := by
  have hr0 : 0 < r := by linarith
  have ha0 : 0 < a := by linarith
  let u := a - 2 * r
  let v := r * (a + 1)
  have hu : 0 < u := by dsimp [u]; linarith
  have hv : 0 < v := by dsimp [v]; positivity
  have huv : u ≤ v := by
    have aux := mul_nonneg (by linarith : 0 ≤ r - 1) (by linarith : 0 ≤ a + 1)
    dsimp [u, v]
    nlinarith
  have hu_a : u ≤ a := by dsimp [u]; linarith
  have hlogr : 0 ≤ log r := log_nonneg (by linarith)
  have hlog2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have hlog2' : log (2 : ℝ) ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hu₁ : 0 ≤ log ((a + 1) / u) :=
    log_nonneg ((le_div_iff₀ hu).2 (by linarith))
  have hu₂ : 0 ≤ log (1 + u / v) := log_nonneg (by have := div_nonneg hu.le hv.le; linarith)
  have heq : rivoalF a r =
      u * log r + u * log 2 + u * log ((a + 1) / u) + (u + v) * log (1 + u / v) := by
    have hsum : a * r + a - r = u + v := by dsimp [u, v]; ring
    have hv₁ : r * a + r = v := by dsimp [v]; ring
    have huv₁ : u + v = v * (1 + u / v) := by field_simp; ring
    have hl : log (u + v) = log v + log (1 + u / v) := by
      rw [huv₁, log_mul hv.ne' (by positivity)]
    unfold rivoalF
    change u * log 2 + (r * a + a - r) * log (r * a + a - r)
      - (r * a + r) * log (r * a + r) - u * log u = _
    rw [mul_comm r a, hsum, mul_comm a r, hv₁, hl, log_div (by positivity) hu.ne']
    have hlv : log v = log r + log (a + 1) := log_mul hr0.ne' (by positivity)
    rw [hlv]
    ring
  have huLog2 : u * log 2 ≤ a := by
    calc
      _ ≤ u * 1 := mul_le_mul_of_nonneg_left hlog2' hu.le
      _ ≤ a := by simpa using hu_a
  have huLogA : u * log ((a + 1) / u) ≤ 2 * r + 1 := by
    have hb := log_le_sub_one_of_pos (div_pos (by positivity : 0 < a + 1) hu)
    calc
      _ ≤ u * ((a + 1) / u - 1) := mul_le_mul_of_nonneg_left hb hu.le
      _ = 2 * r + 1 := by
        calc
          _ = a + 1 - u := by field_simp
          _ = _ := by dsimp [u]; ring
  have hvLog : (u + v) * log (1 + u / v) ≤ 2 * a := by
    have htop : log (1 + u / v) ≤ u / v := by
      have h := log_le_sub_one_of_pos (by positivity : 0 < 1 + u / v)
      linarith
    have hfrac : u / v ≤ 1 := (div_le_iff₀ hv).2 (by simpa using huv)
    calc
      _ ≤ (u + v) * (u / v) := mul_le_mul_of_nonneg_left htop (by positivity)
      _ = u * (1 + u / v) := by field_simp; ring
      _ ≤ u * 2 := mul_le_mul_of_nonneg_left (by linarith) hu.le
      _ ≤ 2 * a := by linarith
  have hlowF : -(6 * a + 2 * r * log r) ≤ rivoalF a r - a * log r := by
    have h₁ : 0 ≤ u * log 2 := mul_nonneg hu.le hlog2
    have h₂ : 0 ≤ u * log ((a + 1) / u) := mul_nonneg hu.le hu₁
    have h₃ : 0 ≤ (u + v) * log (1 + u / v) := mul_nonneg (by positivity) hu₂
    rw [heq]
    dsimp [u] at *
    nlinarith
  have hhighF : rivoalF a r - a * log r ≤ 6 * a + 2 * r * log r := by
    have hn : 0 ≤ 2 * r * log r := by positivity
    rw [heq]
    dsimp [u] at *
    nlinarith
  refine ⟨abs_le.2 ⟨hlowF, hhighF⟩, ?_⟩
  have hloglower : log 2 ≤ log (2 * r + 1) :=
    log_le_log (by norm_num) (by linarith)
  have hlogupper : log (2 * r + 1) ≤ 3 * log r := by
    calc
      _ ≤ log (r ^ (3 : ℕ)) := by
        apply log_le_log (by positivity)
        have hh : 0 ≤ (r - 2) * (r ^ 2 + 2 * r + 2) :=
          mul_nonneg (by linarith) (by positivity)
        nlinarith
      _ = _ := by rw [log_pow]; norm_num
  have hglo : 0 ≤ (2 * r + 1) * log (2 * r + 1) - 2 * r * log 2 := by
    have h := mul_le_mul_of_nonneg_left hloglower (by positivity : 0 ≤ 2 * r + 1)
    linarith
  have hghi : (2 * r + 1) * log (2 * r + 1) - 2 * r * log 2 ≤ 9 * r * log r := by
    have h := mul_le_mul_of_nonneg_left hlogupper (by positivity : 0 ≤ 2 * r + 1)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * r + 1 ≤ 3 * r by linarith) hlogr
    have hn : 0 ≤ 2 * r * log 2 := by positivity
    nlinarith
  have hg : rivoalG a r - (1 + log 2) * a =
      (2 * r + 1) * log (2 * r + 1) - 2 * r * log 2 := by unfold rivoalG; ring
  rw [hg, abs_of_nonneg hglo]
  exact hghi

theorem prove_claim_15 : claim_15 := by
  refine ⟨6, 2, 9, 1, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro a r _ha hr h
  apply rivoal_growth_bounds
  · exact_mod_cast h
  · exact_mod_cast hr

open scoped BigOperators Topology
open Filter
open Polynomial

noncomputable def rivoalPolylogComplex (i : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k / ((k : ℂ) + 1) ^ i

noncomputable def nikishinApproximation (a b n : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ,
    (∏ j ∈ Finset.range (a * n + b - 1), ((k : ℂ) - j)) /
      ((∏ j ∈ Finset.range n, ((k : ℂ) + j + 1) ^ a) * ((k : ℂ) + n + 1) ^ b) *
      z ^ (-(k : ℤ))

noncomputable def nikishinLinearForm (a : ℕ) (Q : ℕ → ℂ[X]) (z : ℂ) : ℂ :=
  (Q 0).eval z + ∑ i ∈ Finset.Icc 1 a, (Q i).eval z * rivoalPolylogComplex i (1 / z)

def claim_3 : Prop :=
  ∀ (a b n : ℕ), 1 ≤ b → b ≤ a →
    ∃ Q : ℕ → ℂ[X],
      (∀ i ∈ Finset.Icc 1 b, (Q i).natDegree ≤ n) ∧
      (∀ i ≤ a, i = 0 ∨ b < i → if n = 0 then Q i = 0 else (Q i).natDegree ≤ n - 1) ∧
      (∀ z : ℂ, 1 < ‖z‖ → nikishinLinearForm a Q z = nikishinApproximation a b n z) ∧
      ∃ C R : ℝ, 0 < C ∧ 1 < R ∧
        ∀ z : ℂ, R ≤ ‖z‖ → ‖nikishinLinearForm a Q z‖ ≤ C * ‖z‖ ^ (1 - (a : ℤ) * n - b)

noncomputable def rivoalZetaAt (n : ℕ) : ℝ :=
  ∑' k : ℕ, (((k : ℝ) + 1) ^ n)⁻¹

def claim_5 : Prop :=
  ∀ a : ℕ, 2 ≤ a →
    ∃ x ∈ insert (Real.log 2) (rivoalZetaAt '' Set.Icc 2 a), Irrational x

noncomputable def rivoalDelta (a : ℕ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ
    (insert 1 (rivoalZetaAt '' {j : ℕ | 3 ≤ j ∧ j ≤ a ∧ Odd j})))

noncomputable def rivoalBoundF (a r : ℝ) : ℝ :=
  (a - 2 * r) * Real.log 2 + (r * a + a - r) * Real.log (r * a + a - r)
    - (r * a + r) * Real.log (r * a + r) - (a - 2 * r) * Real.log (a - 2 * r)

noncomputable def rivoalBoundG (a r : ℝ) : ℝ :=
  a + (a - 2 * r) * Real.log 2 + (2 * r + 1) * Real.log (2 * r + 1)

def claim_14 : Prop :=
  ∀ a r : ℕ, Odd a → 3 ≤ a → 1 ≤ r → 2 * r < a →
    rivoalBoundF a r / rivoalBoundG a r ≤ (rivoalDelta a : ℝ)

noncomputable def rivoalIdealR (a : ℕ) : ℝ := (a : ℝ) * (Real.log (a : ℝ))⁻¹ ^ (2 : ℕ)

def rivoalNearestR (a r : ℕ) : Prop :=
  2 * r < a ∧ ∀ s : ℕ, 2 * s < a →
    |(r : ℝ) - rivoalIdealR a| ≤ |(s : ℝ) - rivoalIdealR a|

def claim_16 : Prop :=
  ∀ r : ℕ → ℕ, (∀ᶠ a : ℕ in atTop, rivoalNearestR a (r a)) →
      Tendsto (fun a : ℕ => (a : ℝ) * Real.log (r a) / ((a : ℝ) * Real.log a)) atTop (𝓝 1) ∧
      Tendsto (fun a : ℕ => (r a : ℝ) * Real.log (r a) / a) atTop (𝓝 0) ∧
      Tendsto (fun a : ℕ => (rivoalBoundF a (r a) / rivoalBoundG a (r a)) /
          (Real.log a / (1 + Real.log 2))) atTop (𝓝 1)

open Polynomial Filter
open scoped Topology

noncomputable def nikishinLcoeff (k : ℕ) : ℂ := ((k : ℂ) + 1)⁻¹

noncomputable def nikishinNcoeff (k : ℕ) : ℂ :=
  (k : ℂ) / (((k : ℂ) + 1) * ((k : ℂ) + 2))

theorem nikishin_summable_of_bounded (c : ℕ → ℂ) (M : ℝ) (hc : ∀ k, ‖c k‖ ≤ M)
    (x : ℂ) (hx : ‖x‖ < 1) : Summable (fun k : ℕ => c k * x ^ k) := by
  have hgeom : Summable (fun k : ℕ => ‖x‖ ^ k) := summable_geometric_of_lt_one (norm_nonneg _) hx
  refine (hgeom.mul_left M).of_norm_bounded fun k => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hc k) (pow_nonneg (norm_nonneg _) _)

theorem nikishin_Lcoeff_bound (k : ℕ) : ‖nikishinLcoeff k‖ ≤ 1 := by
  have heq : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
  rw [nikishinLcoeff, heq, norm_inv, Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)

theorem nikishin_Ncoeff_bound (k : ℕ) : ‖nikishinNcoeff k‖ ≤ 1 := by
  have h₁ : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
  have h₂ : (k : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) := by push_cast; rfl
  have hn₁ : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [h₁, Complex.norm_natCast]
    push_cast
    rfl
  have hn₂ : ‖(k : ℂ) + 2‖ = (k : ℝ) + 2 := by
    rw [h₂, Complex.norm_natCast]
    push_cast
    rfl
  rw [nikishinNcoeff, norm_div, norm_mul, Complex.norm_natCast, hn₁, hn₂]
  exact (div_le_one (by positivity)).2 (by nlinarith [show (0 : ℝ) ≤ k by positivity])

theorem nikishin_powerseries (c : ℕ → ℂ) (M : ℝ) (hc : ∀ k, ‖c k‖ ≤ M) :
    HasFPowerSeriesAt (fun x : ℂ => ∑' k, c k * x ^ k) (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  rw [hasFPowerSeriesAt_iff']
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with x hx
  have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have h := (nikishin_summable_of_bounded c M hc x hx').hasSum
  have he (n : ℕ) : (FormalMultilinearSeries.ofScalars ℂ c).coeff n = c n := by
    change FormalMultilinearSeries.ofScalars ℂ c n (fun _ => (1 : ℂ)) = c n
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp
  simpa only [sub_zero, he, smul_eq_mul, mul_comm] using h

theorem nikishin_powerseries_coefficients_zero (c : ℕ → ℂ) (M : ℝ) (hc : ∀ k, ‖c k‖ ≤ M)
    (hzero : ∀ x : ℂ, x ≠ 0 → ‖x‖ < 1 → (∑' k, c k * x ^ k) = 0) : ∀ k, c k = 0 := by
  let f (x : ℂ) := ∑' k, c k * x ^ k
  have hp := nikishin_powerseries c M hc
  have hpunc : f =ᶠ[𝓝[≠] (0 : ℂ)] 0 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with x hne hx
    exact hzero x hne (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hcent : f 0 = 0 := tendsto_nhds_unique
    (hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hpunc.symm)
  have hfull : f =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with x hx
    by_cases hx0 : x = 0
    · simpa [hx0] using hcent
    · exact hzero x hx0 (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hfs := hp.eq_zero_of_eventually hfull
  intro k
  have h := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p k (fun _ => 1)) hfs
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using h

theorem nikishin_shifted_hasSum (c : ℕ → ℂ) (x : ℂ) (hc : Summable (fun k : ℕ => c k * x ^ k)) :
    HasSum (fun k : ℕ => (match k with | 0 => 0 | j + 1 => c j) * x ^ k)
      (x * ∑' k, c k * x ^ k) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, pow_zero, zero_mul, sub_zero]
  exact (hc.hasSum.mul_left x).congr_fun (fun k => by rw [pow_succ]; ring)

theorem nikishin_affine_eval {P : ℂ[X]} (hP : P.natDegree ≤ 1) (z : ℂ) :
    P.eval z = P.coeff 1 * z + P.coeff 0 := by
  have heq : P = C (P.coeff 1) * X + C (P.coeff 0) := by
    ext k
    rcases k with _ | (_ | k)
    · simp
    · simp
    · have hz : P.coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simpa [coeff_add, coeff_C_mul, coeff_X, coeff_C, Nat.ne_of_gt (by omega : 0 < k + 2),
        show k + 2 ≠ 1 by omega] using hz
  conv_lhs => rw [heq]
  simp

set_option maxHeartbeats 1200000 in
theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  obtain ⟨Q, hQ₁, hQ₀, heq, _⟩ := h 1 1 1 (by decide) (by decide)
  let A := (Q 1).coeff 1
  let B := (Q 1).coeff 0
  let D := (Q 0).coeff 0
  have h₁ : (Q 1).natDegree ≤ 1 := hQ₁ 1 (by simp)
  have h₀ : (Q 0).natDegree ≤ 0 := by simpa using hQ₀ 0 (by decide) (Or.inl rfl)
  have hQzero : Q 0 = C D := eq_C_of_natDegree_le_zero h₀
  let T (k : ℕ) := B * nikishinLcoeff k - nikishinNcoeff k
  let S : ℕ → ℂ := fun k => A * nikishinLcoeff k +
    (match k with | 0 => 0 | j + 1 => T j) + (if k = 1 then D else 0)
  have hT (k : ℕ) : ‖T k‖ ≤ ‖B‖ + 1 := by
    unfold T
    exact (norm_sub_le _ _).trans (by
      rw [norm_mul]
      linarith [mul_le_of_le_one_right (norm_nonneg B) (nikishin_Lcoeff_bound k), nikishin_Ncoeff_bound k])
  have hS (k : ℕ) : ‖S k‖ ≤ ‖A‖ + (‖B‖ + 1) + ‖D‖ := by
    have hshift : ‖(match k with | 0 => (0 : ℂ) | j + 1 => T j)‖ ≤ ‖B‖ + 1 := by
      cases k with
      | zero => simp; positivity
      | succ k => exact hT k
    have hd : ‖(if k = 1 then D else (0 : ℂ))‖ ≤ ‖D‖ := by split <;> simp
    unfold S
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ hshift)) hd
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg A) (nikishin_Lcoeff_bound k)
  have hzeros (x : ℂ) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) : (∑' k, S k * x ^ k) = 0 := by
    let L := ∑' k, nikishinLcoeff k * x ^ k
    let N := ∑' k, nikishinNcoeff k * x ^ k
    have hsL := (nikishin_summable_of_bounded nikishinLcoeff 1 nikishin_Lcoeff_bound x hx).hasSum
    have hsN := (nikishin_summable_of_bounded nikishinNcoeff 1 nikishin_Ncoeff_bound x hx).hasSum
    have hsT : HasSum (fun k => T k * x ^ k) (B * L - N) := by
      refine (hsL.mul_left B |>.sub hsN).congr_fun fun k => ?_
      unfold T
      ring
    have hsShift : HasSum (fun k => (match k with | 0 => 0 | j + 1 => T j) * x ^ k) (x * (B * L - N)) := by
      simpa only [hsT.tsum_eq] using nikishin_shifted_hasSum T x hsT.summable
    have hsD : HasSum (fun k => (if k = 1 then D else (0 : ℂ)) * x ^ k) (D * x) := by
      refine (hasSum_ite_eq 1 (D * x)).congr_fun fun k => ?_
      by_cases hk : k = 1 <;> simp [hk]
    have hs : HasSum (fun k => S k * x ^ k) (A * L + x * (B * L - N) + D * x) := by
      refine ((hsL.mul_left A).add hsShift |>.add hsD).congr_fun fun k => ?_
      unfold S
      ring
    rw [hs.tsum_eq]
    have hz : 1 < ‖x⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hx0)).2 hx
    have he := heq x⁻¹ hz
    have hl : rivoalPolylogComplex 1 (1 / x⁻¹) = L := by
      unfold rivoalPolylogComplex L nikishinLcoeff
      simp only [one_div, inv_inv, pow_one, div_eq_mul_inv, mul_comm, mul_one]
    have hn : nikishinApproximation 1 1 1 x⁻¹ = N := by
      unfold nikishinApproximation N nikishinNcoeff
      norm_num [Finset.prod_range_succ, zpow_neg, zpow_natCast, inv_pow, inv_inv]
      congr 1
      funext k
      ring
    rw [nikishinLinearForm, Finset.Icc_self, Finset.sum_singleton, hQzero, eval_C,
        nikishin_affine_eval h₁, hl, hn] at he
    change D + (A * x⁻¹ + B) * L = N at he
    field_simp [hx0] at he
    linear_combination he
  have hall := nikishin_powerseries_coefficients_zero S _ hS hzeros
  have ha : A = 0 := by simpa [S, nikishinLcoeff] using hall 0
  have hb₂ := hall 2
  have hb₃ := hall 3
  norm_num [S, T, ha, nikishinLcoeff, nikishinNcoeff] at hb₂ hb₃
  have hbad : (1 : ℂ) = 0 := by linear_combination 12 * hb₂ - 18 * hb₃
  exact one_ne_zero hbad

open Real

theorem rivoal_ideal_reciprocal :
    Tendsto (fun a : ℕ => (rivoalIdealR a)⁻¹) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun a : ℕ => (a : ℝ)) atTop atTop)
  simpa [rivoalIdealR, div_eq_mul_inv, mul_comm, Function.comp_def] using h

theorem rivoal_log_large : Tendsto (fun a : ℕ => Real.log (a : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem rivoal_ideal_large : Tendsto rivoalIdealR atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hlog := rivoal_log_large.eventually_gt_atTop 2
  have hsmall := rivoal_ideal_reciprocal.eventually_lt_const (show 0 < (max b 1)⁻¹ by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlog, hsmall] with a ha hl hs
  have hpos : 0 < rivoalIdealR a := by
    unfold rivoalIdealR
    exact mul_pos (by exact_mod_cast ha) (pow_pos (inv_pos.mpr (by linarith)) _)
  exact (le_max_left b 1).trans (inv_lt_inv₀ hpos (by positivity) |>.mp hs).le

theorem rivoal_rounded_close {r : ℕ → ℕ}
    (hr : ∀ᶠ a : ℕ in atTop, rivoalNearestR a (r a)) :
    ∀ᶠ a : ℕ in atTop, |(r a : ℝ) - rivoalIdealR a| ≤ 1 := by
  have hlog := rivoal_log_large.eventually_gt_atTop 2
  filter_upwards [hr, eventually_gt_atTop (0 : ℕ), hlog] with a h ha hl
  let s := ⌊rivoalIdealR a⌋₊
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have lh : 0 < Real.log a := by linarith
  have hpos : 0 < rivoalIdealR a := mul_pos ha' (pow_pos (inv_pos.mpr lh) _)
  have hf : (s : ℝ) ≤ rivoalIdealR a := Nat.floor_le hpos.le
  have ht : rivoalIdealR a < (s : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs : 2 * s < a := by
    have half : 2 * rivoalIdealR a < (a : ℝ) := by
      unfold rivoalIdealR
      rw [inv_pow, ← div_eq_mul_inv, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      have hsq : 2 < Real.log a ^ 2 := by nlinarith
      simpa only [mul_comm (2 : ℝ) (a : ℝ)] using mul_lt_mul_of_pos_left hsq ha'
    exact_mod_cast (show 2 * (s : ℝ) < (a : ℝ) by linarith)
  refine (h.2 s hs).trans ?_
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem rivoal_rounding_limits {r : ℕ → ℕ}
    (hr : ∀ᶠ a : ℕ in atTop, rivoalNearestR a (r a)) :
    Tendsto (fun a : ℕ => Real.log (r a) / Real.log a) atTop (𝓝 1) ∧
    Tendsto (fun a : ℕ => (r a : ℝ) * Real.log (r a) / a) atTop (𝓝 0) := by
  have hlog := rivoal_log_large
  have hclose := rivoal_rounded_close hr
  have hratioError : Tendsto (fun a : ℕ => (r a : ℝ) / rivoalIdealR a - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ rivoal_ideal_reciprocal
    filter_upwards [hclose, rivoal_ideal_large.eventually_gt_atTop 0] with a h ht
    have heq : (r a : ℝ) / rivoalIdealR a - 1 =
        ((r a : ℝ) - rivoalIdealR a) / rivoalIdealR a := by field_simp
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos ht, ← one_div]
    exact (div_le_div_iff_of_pos_right ht).mpr h
  have hratio : Tendsto (fun a : ℕ => (r a : ℝ) / rivoalIdealR a) atTop (𝓝 1) := by
    simpa using hratioError.add_const 1
  have hrpos := hratio.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)
  have hlogratio := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have hinvlog := hlog.inv_tendsto_atTop
  have hloglog : Tendsto (fun a : ℕ => Real.log (Real.log a) / Real.log a) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlog
    simpa [Function.comp_def] using h
  have hlogR : Tendsto (fun a : ℕ => Real.log (r a) / Real.log a) atTop (𝓝 1) := by
    have herror := hlogratio.mul hinvlog
    have hsmall := hloglog.const_mul (2 : ℝ)
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := (hone.sub hsmall).add herror
    simp only [mul_zero, sub_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℕ), hlog.eventually_gt_atTop 0,
      hrpos, rivoal_ideal_large.eventually_gt_atTop 0] with a ha hl hrap hit
    have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have heq : (r a : ℝ) = (r a : ℝ) / rivoalIdealR a * rivoalIdealR a :=
      (div_mul_cancel₀ _ hit.ne').symm
    have hlogeq : Real.log (r a) = Real.log ((r a : ℝ) / rivoalIdealR a) +
        (Real.log a - 2 * Real.log (Real.log a)) := by
      calc
        _ = Real.log (((r a : ℝ) / rivoalIdealR a) * rivoalIdealR a) := congrArg Real.log heq
        _ = _ := by
          rw [Real.log_mul hrap.ne' hit.ne']
          congr 1
          unfold rivoalIdealR
          rw [inv_pow, ← div_eq_mul_inv, Real.log_div ha'.ne' (pow_ne_zero _ hl.ne'), Real.log_pow]
          norm_num
    change 1 - 2 * (Real.log (Real.log a) / Real.log a) +
      Real.log ((r a : ℝ) / rivoalIdealR a) * (Real.log a)⁻¹ = Real.log (r a) / Real.log a
    rw [hlogeq]
    field_simp [hl.ne']
    ring
  refine ⟨hlogR, ?_⟩
  have h := (hratio.mul hlogR).mul hinvlog
  simp only [one_mul, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlog.eventually_gt_atTop 0] with a ha hl
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  dsimp [rivoalIdealR]
  field_simp [hl.ne']

theorem prove_claim_16 : claim_16 := by
  intro r hr
  have ⟨hrlog, hsmall⟩ := rivoal_rounding_limits hr
  have hpos := eventually_gt_atTop (0 : ℕ)
  have hlogpos := rivoal_log_large.eventually_gt_atTop 0
  have hrange : ∀ᶠ a : ℕ in atTop, 2 * (r a : ℝ) < a ∧ 2 ≤ (r a : ℝ) := by
    filter_upwards [hr, rivoal_rounded_close hr, rivoal_ideal_large.eventually_ge_atTop 3] with a ha hclose hlarge
    exact ⟨by exact_mod_cast ha.1, by linarith [(abs_le.mp hclose).1]⟩
  refine ⟨hrlog.congr' ?_, hsmall, ?_⟩
  · filter_upwards [hpos] with a ha
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
  let c : ℝ := 1 + Real.log 2
  have hc : 0 < c := by dsimp [c]; linarith [Real.log_nonneg (show 1 ≤ (2 : ℝ) by norm_num)]
  have hFerror : Tendsto (fun a : ℕ => (rivoalBoundF a (r a) - (a : ℝ) * Real.log (r a)) /
      ((a : ℝ) * Real.log a)) atTop (𝓝 0) := by
    have hbound := (rivoal_log_large.inv_tendsto_atTop.const_mul (6 : ℝ)).add
      ((hsmall.const_mul (2 : ℝ)).mul rivoal_log_large.inv_tendsto_atTop)
    simp only [mul_zero, add_zero] at hbound
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hrange, hpos, hlogpos] with a ha hn hl
    have hh := (rivoal_growth_bounds a (r a) ha.1 ha.2).1
    have hn' : 0 < (a : ℝ) := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hn' hl)]
    apply (div_le_iff₀ (mul_pos hn' hl)).2
    have heq : (6 * (Real.log a)⁻¹ +
        2 * ((r a : ℝ) * Real.log (r a) / a) * (Real.log a)⁻¹) * ((a : ℝ) * Real.log a) =
        6 * (a : ℝ) + 2 * (r a : ℝ) * Real.log (r a) := by
      field_simp [hn'.ne', hl.ne']
    change _ ≤ (6 * (Real.log a)⁻¹ +
      2 * ((r a : ℝ) * Real.log (r a) / a) * (Real.log a)⁻¹) * ((a : ℝ) * Real.log a)
    rw [heq]
    exact hh
  have hGerror : Tendsto (fun a : ℕ => (rivoalBoundG a (r a) - c * a) / (a : ℝ)) atTop (𝓝 0) := by
    have hbound := hsmall.const_mul (9 : ℝ)
    simp only [mul_zero] at hbound
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hrange, hpos] with a ha hn
    have hh := (rivoal_growth_bounds a (r a) ha.1 ha.2).2
    have hn' : 0 < (a : ℝ) := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn']
    apply (div_le_iff₀ hn').2
    rw [mul_assoc, div_mul_cancel₀ _ hn'.ne']
    simpa only [rivoalBoundG, rivoalG, c, mul_assoc] using hh
  have hF : Tendsto (fun a : ℕ => rivoalBoundF a (r a) / ((a : ℝ) * Real.log a)) atTop (𝓝 1) := by
    have h := hFerror.add hrlog
    simp only [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hpos, hlogpos] with a ha hl
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp [hl.ne']
    ring
  have hG : Tendsto (fun a : ℕ => rivoalBoundG a (r a) / a) atTop (𝓝 c) := by
    have h := hGerror.add_const c
    simp only [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hpos] with a ha
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
    ring
  have h := (hF.div hG hc.ne').const_mul c
  rw [mul_one_div_cancel hc.ne'] at h
  refine h.congr' ?_
  filter_upwards [hpos, hlogpos, hG.eventually_const_lt hc] with a ha hl hga
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hga' : rivoalBoundG a (r a) ≠ 0 := by intro hh; simp [hh] at hga
  change c * ((rivoalBoundF a (r a) / ((a : ℝ) * Real.log a)) / (rivoalBoundG a (r a) / a)) =
    (rivoalBoundF a (r a) / rivoalBoundG a (r a)) / (Real.log a / c)
  field_simp [hl.ne', hc.ne', hga']

noncomputable def rivoalPolylog (a : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ k / ((k : ℝ) + 1) ^ a

noncomputable def citedFamily (a : ℕ) (x : ℝ) (i : Fin (a + 1)) : ℝ :=
  if i.val = 0 then 1 else rivoalPolylog i.val x

def claim_4 : Prop :=
  ∀ (a : ℕ), 1 ≤ a → ∀ (p q : ℤ), q ≠ 0 →
    |p| ^ a * (4 * (a : ℤ)) ^ (a * (a - 1)) < |q| →
      LinearIndependent ℚ (citedFamily a ((p : ℝ) / q))

theorem rivoalPolylog_zero (a : ℕ) : rivoalPolylog a 0 = 1 := by
  unfold rivoalPolylog
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have hinj := (h 1 (by decide) 0 1 (by decide) (by norm_num)).injective
  have heq : citedFamily 1 0 0 = citedFamily 1 0 1 := by
    norm_num [citedFamily, rivoalPolylog_zero]
  have hi : (0 : Fin 2) = 1 := by
    apply hinj
    simpa using heq
  exact (by decide : (0 : Fin 2) ≠ 1) hi

open MeasureTheory Filter
open scoped BigOperators Topology
open Finset

def admissibleRivoal (a r : ℕ) : Prop := 1 ≤ r ∧ 2 * r < a

noncomputable def rising (t : ℂ) (m : ℕ) : ℂ :=
  ∏ j ∈ range m, (t + j)

noncomputable def rivoalNumerator (a r n : ℕ) (t : ℂ) : ℂ :=
  (n.factorial : ℂ) ^ (a - 2 * r) *
    rising (t - ((r * n : ℕ) : ℂ) + 1) (r * n) *
    rising (t + n + 2) (r * n)

noncomputable def rivoalRational (a r n : ℕ) (t : ℂ) : ℂ :=
  rivoalNumerator a r n t / rising (t + 1) (n + 1) ^ a

noncomputable def rivoalTerm (a r n : ℕ) (z : ℂ) (k : ℕ) : ℂ :=
  rivoalRational a r n k * z ^ (-(k : ℤ))

noncomputable def rivoalSeries (a r n : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, rivoalTerm a r n z k

noncomputable def rivoalCoeff (a r n i j : ℕ) : ℂ :=
  iteratedDeriv (a - i)
    (fun t : ℂ => rivoalNumerator a r n t /
      (∏ l ∈ (range (n + 1)).erase j, (t + l + 1) ^ a))
    (-((j : ℂ) + 1)) /
    ((a - i).factorial : ℂ)

noncomputable def rivoalP (a r n i : ℕ) (z : ℂ) : ℂ :=
  if i = 0 then
    -(∑ l ∈ range a, ∑ j ∈ range n,
      rivoalCoeff a r n (l + 1) (j + 1) *
        ∑ k ∈ range (j + 1), z ^ (j + 1 - k) / ((k : ℂ) + 1) ^ (l + 1))
  else
    ∑ j ∈ range (n + 1), rivoalCoeff a r n i j * z ^ j

noncomputable def zetaPositive (m : ℕ) : ℂ :=
  ∑' k : ℕ, (((k : ℂ) + 1) ^ m)⁻¹

noncomputable def rivoalCube (a : ℕ) : Set (Fin (a + 1) → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc 0 1

noncomputable def coordProduct {a : ℕ} (x : Fin (a + 1) → ℝ) : ℂ :=
  ∏ i, (x i : ℂ)

noncomputable def rivoalIntegrand (a r n : ℕ) (z : ℂ) (x : Fin (a + 1) → ℝ) : ℂ :=
  (((∏ i, (x i : ℂ) ^ r * (1 - x i)) / (z - coordProduct x) ^ (2 * r + 1)) ^ n) /
    (z - coordProduct x) ^ 2

def claim_7 : Prop :=
  ∀ (a r n : ℕ) (z : ℂ), admissibleRivoal a r → 1 ≤ ‖z‖ →
    Summable (rivoalTerm a r n z)

def claim_9 : Prop :=
  ∀ (a r n : ℕ), admissibleRivoal a r → Even n → Odd a → 3 ≤ a →
    rivoalSeries a r n 1 =
      rivoalP a r n 0 1 +
        ∑ i ∈ range ((a - 1) / 2),
          rivoalP a r n (2 * (i + 1) + 1) 1 * zetaPositive (2 * (i + 1) + 1)

def claim_10 : Prop :=
  ∀ (a r n : ℕ) (z : ℂ), admissibleRivoal a r → 1 ≤ ‖z‖ →
    rivoalSeries a r n z =
      (((2 * r + 1) * n + 1).factorial : ℂ) /
        ((n.factorial : ℂ) ^ (2 * r + 1) * z ^ (-(r + 1 : ℤ) * n - 2)) *
          (∫ x in rivoalCube a, rivoalIntegrand a r n z x)

def claim_11 : Prop :=
  ∀ (a r : ℕ), admissibleRivoal a r →
    ∃ limit : ℝ,
      Tendsto (fun n : ℕ => ‖rivoalSeries a r n 1‖ ^ (1 / (n : ℝ))) atTop (𝓝 limit) ∧
        limit ≤ (2 * (r : ℝ) + 1) ^ (2 * r + 1) *
          ((r * a + r : ℕ) : ℝ) ^ (r * a + r) *
          ((a - 2 * r : ℕ) : ℝ) ^ (a - 2 * r) /
          ((r * a + a - r : ℕ) : ℝ) ^ (r * a + a - r)

def claim_12 : Prop :=
  ∀ (a r i : ℕ), admissibleRivoal a r → i ≤ a →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ‖rivoalP a r n i 1‖ ^ (1 / (n : ℝ)) ≤
        (2 : ℝ) ^ (a - 2 * r) * (2 * (r : ℝ) + 1) ^ (2 * r + 1) + ε

noncomputable def rivoalLCM (n : ℕ) : ℕ :=
  (range n).lcm fun k => k + 1

def claim_13 : Prop :=
  ∀ (a r n i : ℕ), admissibleRivoal a r → i ≤ a →
    ∃ b : ℤ, (rivoalLCM n : ℂ) ^ (a - i) * rivoalP a r n i 1 = (b : ℂ)

def sublinearError (err : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => err n / (n : ℝ)) atTop (𝓝 0)

def claim_8 : Prop :=
  ∀ (N : ℕ) (θ : Fin N → ℝ), 2 ≤ N →
    ∀ (p : Fin N → ℕ → ℤ) (α β : ℝ), 0 < α → α < 1 → 1 < β →
      (∃ error : ℕ → ℝ, sublinearError error ∧
        ∀ᶠ n : ℕ in atTop,
          (∑ i, (p i n : ℝ) * θ i) ≠ 0 ∧
          Real.log |∑ i, (p i n : ℝ) * θ i| = (n : ℝ) * Real.log α + error n) →
      (∀ i, ∃ error : ℕ → ℝ, sublinearError error ∧
        ∀ᶠ n : ℕ in atTop,
          p i n = 0 ∨ Real.log |(p i n : ℝ)| ≤ (n : ℝ) * Real.log β + error n) →
      1 - Real.log α / Real.log β ≤
        (Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) : ℝ)

theorem norm_rising_upper {t : ℂ} {m : ℕ} {b : ℝ}
    (h : ∀ j < m, ‖t + (j : ℂ)‖ ≤ b) : ‖rising t m‖ ≤ b ^ m := by
  rw [rising, norm_prod]
  calc
    (∏ j ∈ range m, ‖t + (j : ℂ)‖) ≤ ∏ _j ∈ range m, b :=
      prod_le_prod₀ (by intros; positivity) (by
        intro j hj
        exact h j (mem_range.mp hj))
    _ = _ := by simp

theorem norm_rising_nat_lower (k n : ℕ) :
    (k : ℝ) ^ (n + 1) ≤ ‖rising ((k : ℂ) + 1) (n + 1)‖ := by
  rw [rising, norm_prod]
  calc
    _ = ∏ _j ∈ range (n + 1), (k : ℝ) := by simp
    _ ≤ _ := by
      apply prod_le_prod₀
      · intros
        positivity
      · intro j _
        have h : (k : ℂ) + 1 + (j : ℂ) = ((k + 1 + j : ℕ) : ℂ) := by push_cast; rfl
        rw [h, Complex.norm_natCast]
        push_cast
        linarith [show (0 : ℝ) ≤ j by positivity]

theorem prove_claim_7 : claim_7 := by
  intro a r n z ⟨hr, ha⟩ hz
  let m := r * n
  let C₀ : ℝ := (n.factorial : ℝ) ^ (a - 2 * r) * 3 ^ (m + m)
  have hs : Summable (fun k : ℕ => C₀ * ((k : ℝ) ^ (2 : ℕ))⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_left C₀
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (r * n + n + 3)] with k hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hknum : ((r * n : ℕ) : ℝ) + n + 3 ≤ k := by exact_mod_cast hk
  have hzle : ‖z ^ (-(k : ℤ))‖ ≤ 1 := by
    rw [zpow_neg, zpow_natCast, norm_inv, norm_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hz)
  have hfirst : ‖rising ((k : ℂ) - ((r * n : ℕ) : ℂ) + 1) m‖ ≤ (3 * k) ^ m := by
    apply norm_rising_upper
    intro j hj
    have hjR : (j : ℝ) ≤ ((r * n : ℕ) : ℝ) := by exact_mod_cast (Nat.le_of_lt hj)
    calc
      _ ≤ ‖((k : ℂ) - ((r * n : ℕ) : ℂ)) + 1‖ + ‖(j : ℂ)‖ := norm_add_le _ _
      _ ≤ ((‖(k : ℂ)‖ + ‖((r * n : ℕ) : ℂ)‖) + ‖(1 : ℂ)‖) + ‖(j : ℂ)‖ :=
        by linarith [norm_add_le ((k : ℂ) - ((r * n : ℕ) : ℂ)) (1 : ℂ),
          norm_sub_le (k : ℂ) ((r * n : ℕ) : ℂ)]
      _ ≤ 3 * k := by simp only [Complex.norm_natCast, norm_one]; linarith
  have hsecond : ‖rising ((k : ℂ) + n + 2) m‖ ≤ (3 * k) ^ m := by
    apply norm_rising_upper
    intro j hj
    have hjR : (j : ℝ) ≤ ((r * n : ℕ) : ℝ) := by exact_mod_cast (Nat.le_of_lt hj)
    have h : ((k : ℂ) + n + 2) + (j : ℂ) = ((k + n + 2 + j : ℕ) : ℂ) := by push_cast; rfl
    rw [h, Complex.norm_natCast]
    push_cast
    linarith
  have hnum : ‖rivoalNumerator a r n k‖ ≤ C₀ * (k : ℝ) ^ (m + m) := by
    unfold rivoalNumerator
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    calc
      _ ≤ (n.factorial : ℝ) ^ (a - 2 * r) * (3 * k) ^ m * (3 * k) ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfirst (by positivity)) hsecond
          (norm_nonneg _) (by positivity)
      _ = _ := by simp only [C₀, mul_pow, pow_add]; ring
  have hden := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) ^ (n + 1))
    (norm_rising_nat_lower k n) a
  have hden' : (k : ℝ) ^ (a * (n + 1)) ≤ ‖rising ((k : ℂ) + 1) (n + 1)‖ ^ a := by
    rw [mul_comm a (n + 1), pow_mul]
    exact hden
  have hpow : m + m + 2 ≤ a * (n + 1) := by
    have hn := Nat.mul_le_mul_right n (show 2 * r ≤ a by omega)
    rw [Nat.mul_assoc, two_mul] at hn
    simp only [m, Nat.mul_add, Nat.mul_one]
    omega
  have hcompare :
      (k : ℝ) ^ (m + m) * (k : ℝ) ^ (2 : ℕ) ≤ ‖rising ((k : ℂ) + 1) (n + 1)‖ ^ a := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ hk1 hpow).trans hden'
  have hDpos : 0 < ‖rising ((k : ℂ) + 1) (n + 1)‖ ^ a :=
    (by positivity : 0 < (k : ℝ) ^ (a * (n + 1))).trans_le hden'
  simp only [rivoalTerm, rivoalRational, norm_mul, norm_div, norm_pow, ← div_eq_mul_inv]
  calc
    _ ≤ ‖rivoalNumerator a r n k‖ / ‖rising ((k : ℂ) + 1) (n + 1)‖ ^ a := by
      exact mul_le_of_le_one_right (by positivity) hzle
    _ ≤ (C₀ * (k : ℝ) ^ (m + m)) / ‖rising ((k : ℂ) + 1) (n + 1)‖ ^ a :=
      div_le_div_of_nonneg_right hnum hDpos.le
    _ ≤ C₀ / (k : ℝ) ^ (2 : ℕ) := by
      apply (div_le_div_iff₀ hDpos (by positivity)).mpr
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcompare (by dsimp [C₀]; positivity)

open MeasureTheory Filter

theorem rivoal_beta (m n : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, (x : ℂ) ^ m * (1 - (x : ℂ)) ^ n) =
      (m.factorial : ℂ) * (n.factorial : ℂ) / ((m + n + 1).factorial : ℂ) := by
  have hu : 0 < ((m : ℂ) + 1).re := by simp; positivity
  have hv : 0 < ((n : ℂ) + 1).re := by simp; positivity
  have h := Complex.betaIntegral_eq_Gamma_mul_div ((m : ℂ) + 1) ((n : ℂ) + 1) hu hv
  have hmn : (m : ℂ) + 1 + ((n : ℂ) + 1) = ((m + n + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  rw [hmn, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
      Complex.Gamma_nat_eq_factorial, Complex.betaIntegral] at h
  simp only [add_sub_cancel_right, Complex.cpow_natCast, intervalIntegral.integral_of_le zero_le_one] at h
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact h

theorem rivoal_cube_beta (a m n : ℕ) :
    (∫ x in rivoalCube a, ∏ i, (x i : ℂ) ^ m * (1 - (x i : ℂ)) ^ n) =
      ((m.factorial : ℂ) * (n.factorial : ℂ) / ((m + n + 1).factorial : ℂ)) ^ (a + 1) := by
  unfold rivoalCube
  change (∫ x, (∏ i : Fin (a + 1), (x i : ℂ) ^ m * (1 - (x i : ℂ)) ^ n)
      ∂ (Measure.pi (fun _ : Fin (a + 1) => (volume : Measure ℝ))).restrict
        (Set.univ.pi fun _ => Set.Icc 0 1)) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    (fun (_ : Fin (a + 1)) (x : ℝ) => (x : ℂ) ^ m * (1 - (x : ℂ)) ^ n)]
  simp_rw [rivoal_beta, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem rivoal_rising_factorial (m k : ℕ) :
    rising ((m : ℂ) + 1) k = ((m + k).factorial : ℂ) / (m.factorial : ℂ) := by
  induction k with
  | zero => simp [rising, Nat.factorial_ne_zero]
  | succ k ih =>
      unfold rising at ⊢
      rw [Finset.prod_range_succ]
      change rising ((m : ℂ) + 1) k * ((m : ℂ) + 1 + k) = _
      rw [ih, Nat.add_succ, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring

theorem rivoal_series_prefix_zero (a r n : ℕ) (z : ℂ) {k : ℕ} (hk : k < r * n) :
    rivoalTerm a r n z k = 0 := by
  have hj : r * n - (k + 1) < r * n := by omega
  have hn : r * n - (k + 1) + (k + 1) = r * n := by omega
  have hzero : rising ((k : ℂ) - ((r * n : ℕ) : ℂ) + 1) (r * n) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
    have hcast : (((r * n - (k + 1) : ℕ)) : ℂ) + ((k : ℂ) + 1) = ((r * n : ℕ) : ℂ) := by
      exact_mod_cast hn
    linear_combination hcast
  unfold rivoalTerm rivoalRational rivoalNumerator
  rw [hzero]
  simp

theorem rivoal_beta_coefficient {a r : ℕ} (ar : admissibleRivoal a r) (n k : ℕ) :
    let K := (2 * r + 1) * n + 1
    let m := r * n + k
    rivoalRational a r n m =
      (K.factorial : ℂ) / (n.factorial : ℂ) ^ (2 * r + 1) *
      (Nat.choose (k + K) K : ℂ) *
      ((m.factorial : ℂ) * (n.factorial : ℂ) / ((m + n + 1).factorial : ℂ)) ^ (a + 1) := by
  let K := (2 * r + 1) * n + 1
  let m := r * n + k
  change rivoalRational a r n m = (K.factorial : ℂ) / (n.factorial : ℂ) ^ (2 * r + 1) *
    (Nat.choose (k + K) K : ℂ) *
    ((m.factorial : ℂ) * (n.factorial : ℂ) / ((m + n + 1).factorial : ℂ)) ^ (a + 1)
  have h₁ : (m : ℂ) - ((r * n : ℕ) : ℂ) + 1 = (k : ℂ) + 1 := by
    simp [m, Nat.cast_add]
  have h₂ : (m : ℂ) + n + 2 = ((m + n + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  have h₃ : m + n + 1 + r * n = k + K := by
    dsimp [m, K]
    simp only [Nat.add_mul, Nat.one_mul, Nat.two_mul]
    omega
  have h₄ : k + r * n = m := Nat.add_comm _ _
  have hchoose := Nat.add_choose_mul_factorial_mul_factorial k K
  have hchooseC : (Nat.choose (k + K) K : ℂ) * (K.factorial : ℂ) =
      (k + K).factorial / (k.factorial : ℂ) := by
    apply (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero k)).2
    exact_mod_cast (show (k + K).choose K * K.factorial * k.factorial = (k + K).factorial by
      simpa only [mul_right_comm] using hchoose)
  have hd : a + 1 = a - 2 * r + (2 * r + 1) := by have := ar.2; omega
  have hpow : (n.factorial : ℂ) ^ (a + 1) =
      (n.factorial : ℂ) ^ (a - 2 * r) * (n.factorial : ℂ) ^ (2 * r + 1) := by
    rw [← pow_add, ← hd]
  unfold rivoalRational rivoalNumerator
  rw [h₁, h₂, rivoal_rising_factorial, rivoal_rising_factorial, rivoal_rising_factorial,
    h₃, h₄, ← Nat.add_assoc m n 1, div_mul_eq_mul_div,
    mul_comm (K.factorial : ℂ), hchooseC]
  simp only [div_pow, mul_pow]
  rw [hpow, pow_succ (m.factorial : ℂ) a, pow_succ ((m + n + 1).factorial : ℂ) a]
  have hn0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hm0 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hk0 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hmn0 : ((m + n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp [hn0, hm0, hk0, hmn0]

theorem rivoal_cube_measurable (a : ℕ) : MeasurableSet (rivoalCube a) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem rivoal_coord_lt_one (a : ℕ) :
    ∀ᵐ x ∂ (volume.restrict (rivoalCube a)), ‖coordProduct x‖ < 1 := by
  have hmem := ae_restrict_mem (μ := volume) (rivoal_cube_measurable a)
  have hx0 : ∀ᵐ x ∂ (volume : Measure (Fin (a + 1) → ℝ)), x 0 ≠ (1 : ℝ) :=
    Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) 0 1
  filter_upwards [hmem, ae_mono Measure.restrict_le_self hx0] with x hx hneq
  have hbounds (i : Fin (a + 1)) : 0 ≤ x i ∧ x i ≤ 1 := hx i (Set.mem_univ i)
  have hnonneg (i : Fin (a + 1)) : 0 ≤ x i := (hbounds i).1
  have hle (i : Fin (a + 1)) : x i ≤ 1 := (hbounds i).2
  unfold coordProduct
  rw [norm_prod]
  simp_rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
  let s := (Finset.univ : Finset (Fin (a + 1))).erase 0
  have hprod : ∏ i ∈ s, x i ≤ 1 := Finset.prod_le_one₀ (fun i _ => hnonneg i) (fun i _ => hle i)
  rw [← Finset.prod_erase_mul _ x (Finset.mem_univ (0 : Fin (a + 1)))]
  exact (mul_le_of_le_one_left (hnonneg 0) hprod).trans_lt (lt_of_le_of_ne (hle 0) hneq)

noncomputable def rivoalBinomialTerm (a r n : ℕ) (z : ℂ) (k : ℕ) (x : Fin (a + 1) → ℝ) : ℂ :=
  let K := (2 * r + 1) * n + 1
  (Nat.choose (k + K) K : ℂ) * (z⁻¹) ^ (K + 1 + k) *
    ∏ i, (x i : ℂ) ^ (r * n + k) * (1 - (x i : ℂ)) ^ n

theorem rivoal_binomial_sum (a r n : ℕ) {z : ℂ} (hz : 1 ≤ ‖z‖)
    (x : Fin (a + 1) → ℝ) (hx : ‖coordProduct x‖ < 1) :
    HasSum (fun k => rivoalBinomialTerm a r n z k x) (rivoalIntegrand a r n z x) := by
  let K := (2 * r + 1) * n + 1
  let P := coordProduct x
  let W := ∏ i, (x i : ℂ) ^ (r * n) * (1 - (x i : ℂ)) ^ n
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  have hP : ‖P / z‖ < 1 := by
    rw [norm_div, div_lt_one (by linarith)]
    exact hx.trans_le hz
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one K hP).mul_left (z⁻¹ ^ (K + 1) * W)
  convert h using 1
  · ext k
    have hp : ∏ i, (x i : ℂ) ^ (r * n + k) * (1 - (x i : ℂ)) ^ n = W * P ^ k := by
      unfold W P coordProduct
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      congr 1
      funext i
      rw [pow_add]
      ring
    unfold rivoalBinomialTerm
    rw [hp, pow_add, div_pow, div_eq_mul_inv, inv_pow]
    change _ = _
    ring
  · have hfac : z - P = z * (1 - P / z) := by field_simp
    have hW : (∏ i : Fin (a + 1), (x i : ℂ) ^ r * (1 - (x i : ℂ))) ^ n = W := by
      unfold W
      rw [← Finset.prod_pow]
      congr 1
      funext i
      rw [mul_pow, ← pow_mul]
    unfold rivoalIntegrand
    change ((∏ i : Fin (a + 1), (x i : ℂ) ^ r * (1 - (x i : ℂ))) / (z - P) ^ (2 * r + 1)) ^ n /
      (z - P) ^ 2 = z⁻¹ ^ (K + 1) * W * (1 / (1 - P / z) ^ (K + 1))
    rw [div_pow, hW, ← pow_mul, div_div, ← pow_add, hfac, mul_pow]
    change W / (z ^ (K + 1) * (1 - P / z) ^ (K + 1)) = _
    simp only [div_eq_mul_inv, mul_inv, inv_pow, one_mul]
    ring

noncomputable def rivoalPrefactor (r n : ℕ) (z : ℂ) : ℂ :=
  (((2 * r + 1) * n + 1).factorial : ℂ) /
    ((n.factorial : ℂ) ^ (2 * r + 1) * z ^ (-(r + 1 : ℤ) * n - 2))

theorem rivoal_integrated_term {a r : ℕ} (ar : admissibleRivoal a r) (n k : ℕ)
    {z : ℂ} (hz : z ≠ 0) :
    rivoalPrefactor r n z * (∫ x in rivoalCube a, rivoalBinomialTerm a r n z k x) =
      rivoalTerm a r n z (r * n + k) := by
  let K := (2 * r + 1) * n + 1
  let m := r * n + k
  let B : ℂ := (m.factorial : ℂ) * (n.factorial : ℂ) / ((m + n + 1).factorial : ℂ)
  have hc : ∫ x in rivoalCube a, rivoalBinomialTerm a r n z k x =
      (Nat.choose (k + K) K : ℂ) * z⁻¹ ^ (K + 1 + k) * B ^ (a + 1) := by
    unfold rivoalBinomialTerm
    rw [integral_const_mul, rivoal_cube_beta]
  have hexp : -(r + 1 : ℤ) * n - 2 = -(((r + 1) * n + 2 : ℕ) : ℤ) := by
    push_cast
    ring
  have hK : K + 1 + k = ((r + 1) * n + 2) + (r * n + k) := by
    dsimp [K]
    simp only [Nat.add_mul, Nat.one_mul, Nat.two_mul]
    omega
  rw [hc, rivoalTerm, rivoal_beta_coefficient ar n k]
  unfold rivoalPrefactor
  simp only [hexp, zpow_neg, zpow_natCast, inv_pow]
  rw [hK, pow_add z ((r + 1) * n + 2) (r * n + k)]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  change (K.factorial : ℂ) / ((n.factorial : ℂ) ^ (2 * r + 1) * _) * _ =
    _ * (z ^ m)⁻¹
  field_simp [hz, hn]
  ring

theorem rivoal_integral_norm (a r n k : ℕ) (z : ℂ) :
    (∫ x in rivoalCube a, ‖rivoalBinomialTerm a r n z k x‖) =
      ‖∫ x in rivoalCube a, rivoalBinomialTerm a r n z k x‖ := by
  let K := (2 * r + 1) * n + 1
  let c : ℂ := (Nat.choose (k + K) K : ℂ) * z⁻¹ ^ (K + 1 + k)
  let f (x : Fin (a + 1) → ℝ) : ℝ := ∏ i, (x i) ^ (r * n + k) * (1 - x i) ^ n
  have hterm (x : Fin (a + 1) → ℝ) : rivoalBinomialTerm a r n z k x = c * (f x : ℂ) := by
    unfold rivoalBinomialTerm f c K
    push_cast
    rfl
  have hnonneg : ∀ᵐ x ∂volume.restrict (rivoalCube a), 0 ≤ f x := by
    filter_upwards [ae_restrict_mem (μ := volume) (rivoal_cube_measurable a)] with x hx
    apply Finset.prod_nonneg
    intro i hi
    have hi0 := (hx i (Set.mem_univ i)).1
    have hi1 : 0 ≤ 1 - x i := sub_nonneg.mpr (hx i (Set.mem_univ i)).2
    positivity
  have hnorm : (∫ x in rivoalCube a, ‖c * (f x : ℂ)‖) =
      (∫ x in rivoalCube a, ‖c‖ * f x) := by
    apply integral_congr_ae
    filter_upwards [hnonneg] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
  simp_rw [hterm]
  rw [hnorm, integral_const_mul, integral_const_mul, integral_complex_ofReal]
  let J : ℝ := ∫ x in rivoalCube a, f x
  change ‖c‖ * J = ‖c * (J : ℂ)‖
  rw [norm_mul c (J : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg_of_ae hnonneg : 0 ≤ J)]

theorem rivoal_binomial_integral_data {a r : ℕ} (ar : admissibleRivoal a r) (n : ℕ)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    let μ : Measure (Fin (a + 1) → ℝ) := volume.restrict (rivoalCube a)
    let F (k : ℕ) := rivoalBinomialTerm a r n z k
    (∀ k, Integrable (F k) μ) ∧ Summable (fun k : ℕ => ∫ x, ‖F k x‖ ∂μ) ∧
      ∀ k, rivoalPrefactor r n z * (∫ x, F k x ∂μ) = rivoalTerm a r n z (k + r * n) := by
  let μ : Measure (Fin (a + 1) → ℝ) := volume.restrict (rivoalCube a)
  let F (k : ℕ) := rivoalBinomialTerm a r n z k
  let C := rivoalPrefactor r n z
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  have hC : C ≠ 0 := by
    unfold C rivoalPrefactor
    refine div_ne_zero ?_ (mul_ne_zero (pow_ne_zero _ ?_) (zpow_ne_zero _ hz0)) <;>
      exact_mod_cast Nat.factorial_ne_zero _
  have hintegrable (k : ℕ) : Integrable (F k) μ := by
    have hcontin : Continuous (F k) := by unfold F rivoalBinomialTerm; fun_prop
    exact hcontin.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  have hseries := prove_claim_7 a r n z ar hz
  have hshift : Summable (fun k : ℕ => rivoalTerm a r n z (k + r * n)) :=
    (summable_nat_add_iff (r * n)).2 hseries
  have hterm (k : ℕ) : C * (∫ x, F k x ∂μ) = rivoalTerm a r n z (k + r * n) := by
    rw [Nat.add_comm k (r * n)]
    exact rivoal_integrated_term ar n k hz0
  have hnorm : Summable (fun k : ℕ => ∫ x, ‖F k x‖ ∂μ) := by
    have h := hshift.norm.mul_left (‖C‖ : ℝ)⁻¹
    refine h.congr fun k => ?_
    rw [← hterm, norm_mul, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hC), one_mul]
    exact (rivoal_integral_norm a r n k z).symm
  exact ⟨hintegrable, hnorm, hterm⟩

theorem prove_claim_10 : claim_10 := by
  intro a r n z ar hz
  let μ : Measure (Fin (a + 1) → ℝ) := volume.restrict (rivoalCube a)
  let F (k : ℕ) := rivoalBinomialTerm a r n z k
  let C := rivoalPrefactor r n z
  have ⟨hintegrable, hnorm, hterm⟩ := rivoal_binomial_integral_data ar n hz
  have hseries := prove_claim_7 a r n z ar hz
  have heq : (∫ x, ∑' k, F k x ∂μ) = (∫ x, rivoalIntegrand a r n z x ∂μ) := by
    apply integral_congr_ae
    filter_upwards [rivoal_coord_lt_one a] with x hx
    exact (rivoal_binomial_sum a r n hz x hx).tsum_eq
  have hprefix : ∑ k ∈ Finset.range (r * n), rivoalTerm a r n z k = 0 :=
    Finset.sum_eq_zero (fun _ hk => rivoal_series_prefix_zero a r n z (Finset.mem_range.mp hk))
  change rivoalSeries a r n z = C * (∫ x, rivoalIntegrand a r n z x ∂μ)
  calc
    _ = ∑' k, rivoalTerm a r n z (k + r * n) := by
      unfold rivoalSeries
      simpa only [hprefix, zero_add] using (hseries.sum_add_tsum_nat_add (r * n)).symm
    _ = ∑' k, C * (∫ x, F k x ∂μ) := tsum_congr (fun k => (hterm k).symm)
    _ = _ := by rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hintegrable hnorm, heq]

open Real
open scoped ENNReal

theorem rivoal_beta_max {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    x ^ p * (1 - x) ^ q ≤ (p : ℝ) ^ p * (q : ℝ) ^ q / ((p + q : ℕ) : ℝ) ^ (p + q) := by
  let t : ℝ := (p + q : ℕ)
  let u : ℝ := p / t
  let v : ℝ := q / t
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have ht : 0 < t := by dsimp [t]; positivity
  have hu : 0 < u := div_pos hp' ht
  have hv : 0 < v := div_pos hq' ht
  have huw : u + v = 1 := by
    dsimp [u, v, t]
    push_cast
    field_simp
  have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx₁
  have h := geom_mean_le_arith_mean2_weighted hu.le hv.le (div_nonneg hx hu.le) (div_nonneg h1x hv.le) huw
  have heq : u * (x / u) + v * ((1 - x) / v) = 1 := by field_simp [hu.ne', hv.ne']; ring
  rw [heq] at h
  have hr := pow_le_pow_left₀ (show 0 ≤ (x / u) ^ u * ((1 - x) / v) ^ v by positivity) h (p + q)
  have hup : u * t = p := div_mul_cancel₀ _ ht.ne'
  have hvq : v * t = q := div_mul_cancel₀ _ ht.ne'
  rw [one_pow, mul_pow, ← Real.rpow_natCast ((x / u) ^ u), ← Real.rpow_natCast (((1 - x) / v) ^ v),
      ← Real.rpow_mul (div_nonneg hx hu.le), ← Real.rpow_mul (div_nonneg h1x hv.le)] at hr
  change (x / u) ^ (u * t) * ((1 - x) / v) ^ (v * t) ≤ 1 at hr
  rw [hup, hvq, Real.rpow_natCast, Real.rpow_natCast, div_pow x u, div_pow (1 - x) v,
    div_mul_div_comm] at hr
  have h := (div_le_iff₀ (mul_pos (pow_pos hu _) (pow_pos hv _))).mp hr
  calc
    _ ≤ u ^ p * v ^ q := by simpa only [one_mul] using h
    _ = _ := by dsimp [u, v, t]; rw [div_pow, div_pow, div_mul_div_comm, ← pow_add]

theorem rivoal_prod_amgm {d : ℕ} (hd : 0 < d) (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i, f i) ^ ((d : ℝ)⁻¹) ≤ (∑ i, f i) / d := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hw : ∑ i : Fin d, (d : ℝ)⁻¹ = 1 := by simp [hd']
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin d => (d : ℝ)⁻¹) f
    (fun _ _ => by positivity) hw (fun i _ => hf i)
  rw [← Finset.mul_sum, mul_comm (d : ℝ)⁻¹, ← div_eq_mul_inv] at h
  have hprod (s : Finset (Fin d)) :
      ∏ i ∈ s, f i ^ ((d : ℝ)⁻¹) = (∏ i ∈ s, f i) ^ ((d : ℝ)⁻¹) := by
    symm
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        Real.mul_rpow (hf i) (Finset.prod_nonneg fun j _ => hf j), ih]
  rwa [hprod Finset.univ] at h

theorem rivoal_nthRoot_const_limit (z : ℝ) (hz : 0 < z) :
    Tendsto (fun n : ℕ => z ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h := (Real.continuousAt_const_rpow (a := z) (b := 0) hz.ne').tendsto.comp
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  simpa [Function.comp_def] using h

theorem rivoal_moment_limit {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (f : A → ℝ) (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M) (hμ : 0 < μ.real Set.univ)
    (hnn : ∀ᵐ x ∂μ, 0 ≤ f x) (hle : ∀ᵐ x ∂μ, f x ≤ M) :
    ∃ S : ℝ, S ≤ M ∧ Tendsto (fun n : ℕ => (∫ x, f x ^ n ∂μ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 S) := by
  let U : Set ℝ := {b | 0 ≤ b ∧ ∀ᵐ x ∂μ, f x ≤ b}
  let S := sInf U
  have hU : U.Nonempty := ⟨M, hM, hle⟩
  have hb : BddBelow U := ⟨0, fun _ hz => hz.1⟩
  have hS0 : 0 ≤ S := le_csInf hU fun _ h => h.1
  have hm (n : ℕ) : Integrable (fun x => f x ^ n) μ := by
    refine Integrable.mono' (integrable_const (M ^ n)) (hf.pow_const n).aestronglyMeasurable ?_
    filter_upwards [hnn, hle] with x h0 h1
    rw [Real.norm_of_nonneg (pow_nonneg h0 _)]
    exact pow_le_pow_left₀ h0 h1 _
  have hInt (n : ℕ) : 0 ≤ ∫ x, f x ^ n ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hnn] with x h using pow_nonneg h n
  refine ⟨S, csInf_le hb ⟨hM, hle⟩, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b hbS
    by_cases hb0 : b < 0
    · exact Filter.Eventually.of_forall fun n => hb0.trans_le (Real.rpow_nonneg (hInt n) _)
    let c := (b + S) / 2
    have hc : 0 < c := by dsimp [c]; linarith
    have hcS : c < S := by dsimp [c]; linarith
    let V : Set A := {x | c < f x}
    have hV : MeasurableSet V := measurableSet_lt measurable_const hf
    have hV0 : μ V ≠ 0 := by
      intro h0
      have hh : ∀ᵐ x ∂μ, f x ≤ c := by
        rw [ae_iff]
        simpa [V, not_le] using h0
      exact (not_le_of_gt hcS) (csInf_le hb ⟨hc.le, hh⟩)
    have hVpos : 0 < μ.real V := ENNReal.toReal_pos hV0 (measure_ne_top μ V)
    have ht := (rivoal_nthRoot_const_limit (μ.real V) hVpos).const_mul c
    simp only [mul_one] at ht
    have hbc : b < c := by dsimp [c]; linarith
    filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually_const_lt hbc] with n hn hlow
    refine hlow.trans_le ?_
    have hin : (μ.real V) * c ^ n ≤ ∫ x, f x ^ n ∂μ := by
      rw [← smul_eq_mul, ← integral_indicator_const _ hV]
      refine integral_mono_ae ((integrable_const _).indicator hV) (hm n) ?_
      filter_upwards [hnn] with x hx
      by_cases hxV : x ∈ V
      · rw [Set.indicator_of_mem hxV]
        exact pow_le_pow_left₀ hc.le (le_of_lt hxV) _
      · rw [Set.indicator_of_notMem hxV]
        exact pow_nonneg hx _
    have hpow := Real.rpow_le_rpow (mul_nonneg hVpos.le (pow_nonneg hc.le _)) hin
      (inv_nonneg.2 (Nat.cast_nonneg n))
    rwa [Real.mul_rpow hVpos.le (pow_nonneg hc.le _), Real.pow_rpow_inv_natCast hc.le hn.ne', mul_comm] at hpow
  · intro b hbS
    obtain ⟨c, hcU, hcb⟩ := exists_lt_of_csInf_lt hU hbS
    have hlim := (rivoal_nthRoot_const_limit (μ.real Set.univ) hμ).const_mul c
    simp only [mul_one] at hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually_lt_const hcb] with n hn hhi
    refine lt_of_le_of_lt ?_ hhi
    have hin : (∫ x, f x ^ n ∂μ) ≤ (μ.real Set.univ) * c ^ n := by
      rw [← smul_eq_mul, ← integral_const]
      refine integral_mono_ae (hm n) (integrable_const _) ?_
      filter_upwards [hnn, hcU.2] with x h0 h1 using pow_le_pow_left₀ h0 h1 _
    have hpow := Real.rpow_le_rpow (hInt n) hin (inv_nonneg.2 (Nat.cast_nonneg n))
    rwa [Real.mul_rpow hμ.le (pow_nonneg hcU.1 _), Real.pow_rpow_inv_natCast hcU.1 hn.ne', mul_comm] at hpow

noncomputable def rivoalStirlingError (n : ℕ) : ℝ :=
  (Real.log (n.factorial : ℝ) - ((n : ℝ) * Real.log n - n)) / n

theorem rivoal_log_affine (b c : ℝ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => Real.log (b * n + c) / (n : ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have harg : Tendsto (fun n : ℕ => b * (n : ℝ) + c) atTop atTop :=
    (hn.const_mul_atTop hb).atTop_add (tendsto_const_nhds (x := c))
  have h := (Real.tendsto_pow_log_div_mul_add_atTop b⁻¹ (-b⁻¹ * c) 1
    (inv_ne_zero hb.ne')).comp harg
  have heq (n : ℕ) : b⁻¹ * (b * (n : ℝ) + c) + -b⁻¹ * c = n := by
    field_simp
    ring
  simpa only [Function.comp_def, pow_one, heq] using h

theorem rivoal_stirling_error : Tendsto rivoalStirlingError atTop (𝓝 0) := by
  have hs := (Real.continuousAt_log (show Real.sqrt Real.pi ≠ 0 by positivity)).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hf := hs.div_atTop (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have h := hf.add ((rivoal_log_affine 2 0 (by norm_num)).const_mul (1 / 2 : ℝ))
  simp only [Function.comp_apply, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold rivoalStirlingError
  rw [Stirling.log_stirlingSeq_formula, Real.log_div hn'.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

theorem rivoal_factorial_ratio_limit (s : ℕ) (hs : 0 < s) :
    Tendsto (fun n : ℕ => ((((s * n + 1).factorial : ℝ) / (n.factorial : ℝ) ^ s) ^
      ((n : ℝ)⁻¹))) atTop (𝓝 ((s : ℝ) ^ s)) := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hsn : Tendsto (fun n : ℕ => s * n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact hn.trans (by nlinarith : n ≤ s * n)
  have hf := (rivoal_stirling_error.comp hsn).sub rivoal_stirling_error
  have h := ((hf.const_mul (s : ℝ)).add (rivoal_log_affine (s : ℝ) 1 hs')).add_const
    ((s : ℝ) * Real.log s)
  simp only [sub_zero, mul_zero, zero_add] at h
  have he := Real.continuous_exp.continuousAt.tendsto.comp h
  rw [mul_comm, ← Real.rpow_def_of_pos hs', Real.rpow_natCast] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac (m : ℕ) : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  change Real.exp ((s : ℝ) * (rivoalStirlingError (s * n) - rivoalStirlingError n) +
    Real.log ((s : ℝ) * n + 1) / n + Real.log s * (s : ℝ)) = _
  rw [Real.rpow_def_of_pos (div_pos (hfac _) (pow_pos (hfac _) _))]
  apply congrArg Real.exp
  have hlog : Real.log ((s * n + 1).factorial : ℝ) = Real.log ((s : ℝ) * n + 1) +
      Real.log ((s * n).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (hfac _).ne']
    push_cast
    rfl
  unfold rivoalStirlingError
  rw [Real.log_div (hfac _).ne' (pow_ne_zero _ (hfac _).ne'), Real.log_pow, hlog]
  simp only [Nat.cast_mul, Real.log_mul hs'.ne' hn'.ne']
  field_simp [hs'.ne', hn'.ne']
  ring

noncomputable def rivoalRealProduct {a : ℕ} (x : Fin (a + 1) → ℝ) : ℝ := ∏ i, x i

noncomputable def rivoalAmplitude (a r : ℕ) (x : Fin (a + 1) → ℝ) : ℝ :=
  ((rivoalRealProduct x) ^ r * ∏ i, (1 - x i)) / ((1 - rivoalRealProduct x) ^ (2 * r + 1))

theorem rivoal_amplitude_bound {a r : ℕ} (ar : admissibleRivoal a r)
    (x : Fin (a + 1) → ℝ) (hx : x ∈ rivoalCube a) (hProd : rivoalRealProduct x < 1) :
    0 ≤ rivoalAmplitude a r x ∧ rivoalAmplitude a r x ≤
      ((r * a + r : ℕ) : ℝ) ^ (r * a + r) * ((a - 2 * r : ℕ) : ℝ) ^ (a - 2 * r) /
        ((r * a + a - r : ℕ) : ℝ) ^ (r * a + a - r) := by
  have hxi (i : Fin (a + 1)) : 0 ≤ x i ∧ x i ≤ 1 := hx i (Set.mem_univ i)
  let P := rivoalRealProduct x
  let W : ℝ := ∏ i, (1 - x i)
  let v := P ^ (((a + 1 : ℕ) : ℝ)⁻¹)
  have hP : 0 ≤ P := Finset.prod_nonneg (fun i _ => (hxi i).1)
  have hW : 0 ≤ W := Finset.prod_nonneg (fun i _ => sub_nonneg.2 (hxi i).2)
  have hv : 0 ≤ v := Real.rpow_nonneg hP _
  have hv1 : v < 1 := by
    unfold v
    exact (Real.rpow_lt_rpow hP hProd (by positivity)).trans_eq (Real.one_rpow _)
  have hvpow : v ^ (a + 1) = P := Real.rpow_inv_natCast_pow hP (by omega)
  have hA : W ≤ (1 - v) ^ (a + 1) := by
    have h₁ := rivoal_prod_amgm (d := a + 1) (by omega) x (fun i => (hxi i).1)
    have h₂ := rivoal_prod_amgm (d := a + 1) (by omega) (fun i => 1 - x i)
      (fun i => sub_nonneg.2 (hxi i).2)
    change v ≤ (∑ i, x i) / ((a + 1 : ℕ) : ℝ) at h₁
    change W ^ (((a + 1 : ℕ) : ℝ)⁻¹) ≤ (∑ i, (1 - x i)) / ((a + 1 : ℕ) : ℝ) at h₂
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sub_div, div_self (by positivity)] at h₂
    have hbound : W ^ (((a + 1 : ℕ) : ℝ)⁻¹) ≤ 1 - v := by linarith
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hW _) hbound (a + 1)
    rwa [Real.rpow_inv_natCast_pow hW (by omega)] at h
  have hP_le_v : P ≤ v := by
    rw [← hvpow, pow_succ]
    exact mul_le_of_le_one_left hv (pow_le_one₀ hv hv1.le)
  have hp1 : 0 < 1 - P := sub_pos.2 hProd
  have hvpos : 0 < 1 - v := sub_pos.2 hv1
  refine ⟨div_nonneg (mul_nonneg (pow_nonneg hP _) hW) (pow_nonneg hp1.le _), ?_⟩
  have hsplit : a + 1 = a - 2 * r + (2 * r + 1) := by have := ar.2; omega
  have hsum : r * (a + 1) + (a - 2 * r) = r * a + a - r := by
    have := ar.2
    rw [Nat.mul_succ]
    omega
  calc
    _ ≤ P ^ r * (1 - v) ^ (a + 1) / (1 - v) ^ (2 * r + 1) := by
      apply div_le_div₀ (mul_nonneg (pow_nonneg hP _) (pow_nonneg hvpos.le _))
        (mul_le_mul_of_nonneg_left hA (pow_nonneg hP _)) (pow_pos hvpos _)
      exact pow_le_pow_left₀ hvpos.le (sub_le_sub_left hP_le_v _) _
    _ = v ^ (r * (a + 1)) * (1 - v) ^ (a - 2 * r) := by
      rw [← hvpow, ← pow_mul, mul_comm (a + 1) r]
      conv_lhs => rw [show (1 - v) ^ (a + 1) = (1 - v) ^ (a - 2 * r) * (1 - v) ^ (2 * r + 1) by
        rw [← pow_add, ← hsplit]]
      rw [← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hvpos.ne')]
    _ ≤ _ := by
      have hp : 0 < r * (a + 1) := Nat.mul_pos ar.1 (by omega)
      have hq : 0 < a - 2 * r := by have := ar.2; omega
      have hh := rivoal_beta_max hv hv1.le hp hq
      rw [hsum, Nat.mul_succ r a] at hh
      exact hh

noncomputable def rivoalDensity {a : ℕ} (x : Fin (a + 1) → ℝ) : ℝ :=
  ((1 - rivoalRealProduct x) ^ 2)⁻¹

theorem rivoal_integrand_as_real (a r n : ℕ) (x : Fin (a + 1) → ℝ) :
    rivoalIntegrand a r n 1 x = ((rivoalDensity x * (rivoalAmplitude a r x) ^ n : ℝ) : ℂ) := by
  unfold rivoalIntegrand rivoalAmplitude rivoalDensity rivoalRealProduct coordProduct
  push_cast
  rw [Finset.prod_mul_distrib, ← Finset.prod_pow]
  ring

set_option maxHeartbeats 1200000 in
theorem rivoal_density_finite {a r : ℕ} (ar : admissibleRivoal a r) :
    (∫⁻ x in rivoalCube a, ENNReal.ofReal (rivoalDensity x)) < ⊤ := by
  let μ : Measure (Fin (a + 1) → ℝ) := volume.restrict (rivoalCube a)
  let F (k : ℕ) := rivoalBinomialTerm a r 0 1 k
  have ⟨hint, hs, _⟩ := rivoal_binomial_integral_data ar 0 (z := 1) (by simp)
  have hF (k : ℕ) : ∫⁻ x, ‖F k x‖ₑ ∂μ = ‖∫ x, ‖F k x‖ ∂μ‖ₑ := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint k)]
    exact (Real.eNorm_of_nonneg (integral_nonneg fun x => norm_nonneg (F k x))).symm
  have hbound : ∫⁻ x, ∑' k, ‖F k x‖ₑ ∂μ < ⊤ := by
    have hmeas (k : ℕ) : AEMeasurable (fun x => ‖F k x‖ₑ) μ :=
      (hint k).aestronglyMeasurable.aemeasurable.eNorm
    rw [lintegral_tsum hmeas]
    simp_rw [hF]
    exact (ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)).lt_top
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hbound
  filter_upwards [rivoal_coord_lt_one a] with x hx
  have h0 : 0 ≤ rivoalDensity x := inv_nonneg.2 (sq_nonneg _)
  have he := (rivoal_binomial_sum a r 0 (z := 1) (by simp) x hx).tsum_eq
  rw [rivoal_integrand_as_real, pow_zero, mul_one] at he
  have h := eNorm_tsum_le_tsum_eNorm (f := fun k => F k x)
  rw [he, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h0] at h
  exact h

theorem prove_claim_11 : claim_11 := by
  intro a r ar
  let μ : Measure (Fin (a + 1) → ℝ) := volume.restrict (rivoalCube a)
  let w (x : Fin (a + 1) → ℝ) := ENNReal.ofReal (rivoalDensity x)
  let ν : Measure (Fin (a + 1) → ℝ) := μ.withDensity w
  let f := rivoalAmplitude a r
  let s := 2 * r + 1
  let B : ℝ := ((r * a + r : ℕ) : ℝ) ^ (r * a + r) * ((a - 2 * r : ℕ) : ℝ) ^ (a - 2 * r) /
    ((r * a + a - r : ℕ) : ℝ) ^ (r * a + a - r)
  have hw : Measurable w := by
    unfold w rivoalDensity rivoalRealProduct
    fun_prop
  have hf : Measurable f := by unfold f rivoalAmplitude rivoalRealProduct; fun_prop
  have hw0 (x : Fin (a + 1) → ℝ) : 0 ≤ rivoalDensity x := inv_nonneg.2 (sq_nonneg _)
  have hν : ν Set.univ < ⊤ := by
    rw [show ν = μ.withDensity w from rfl, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact rivoal_density_finite ar
  letI : IsFiniteMeasure ν := ⟨hν⟩
  have hrestrict : ∀ᵐ x ∂μ, x ∈ rivoalCube a ∧ rivoalRealProduct x < 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (rivoal_cube_measurable a), rivoal_coord_lt_one a] with x hx hg
    refine ⟨hx, ?_⟩
    have heq : coordProduct x = (rivoalRealProduct x : ℂ) := by
      unfold coordProduct rivoalRealProduct
      push_cast
      rfl
    have hp : 0 ≤ rivoalRealProduct x := Finset.prod_nonneg (fun i _ => (hx i (Set.mem_univ i)).1)
    rwa [heq, Complex.norm_real, Real.norm_of_nonneg hp] at hg
  have hμ : μ Set.univ = 1 := by
    rw [show μ = volume.restrict (rivoalCube a) from rfl, Measure.restrict_apply_univ]
    change Measure.pi (fun _ : Fin (a + 1) => (volume : Measure ℝ))
      (Set.univ.pi fun _ => Set.Icc 0 1) = 1
    rw [Measure.pi_pi]
    simp [Real.volume_Icc]
  have hνpos : 0 < ν.real Set.univ := by
    have h := calc
      (1 : ℝ≥0∞) = ∫⁻ (_ : Fin (a + 1) → ℝ), (1 : ℝ≥0∞) ∂μ := by simp [hμ]
      _ ≤ ∫⁻ x, w x ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hrestrict] with x hx
        have hp : 0 ≤ rivoalRealProduct x := Finset.prod_nonneg (fun i _ => (hx.1 i (Set.mem_univ i)).1)
        have hh : (1 - rivoalRealProduct x) ^ 2 ≤ 1 := by
          apply pow_le_one₀ (by linarith [hx.2]) (by linarith)
        have hh0 : 0 < (1 - rivoalRealProduct x) ^ 2 := pow_pos (sub_pos.2 hx.2) _
        have hw1 : (1 : ℝ) ≤ rivoalDensity x := (one_le_inv₀ hh0).2 hh
        simpa [w] using ENNReal.ofReal_le_ofReal hw1
      _ = ν Set.univ := by simp [ν, withDensity_apply _ MeasurableSet.univ]
    exact ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le h)) hν.ne
  have hb : ∀ᵐ x ∂ν, 0 ≤ f x ∧ f x ≤ B := by
    apply (withDensity_absolutelyContinuous μ w).ae_le
    filter_upwards [hrestrict] with x hx using rivoal_amplitude_bound ar x hx.1 hx.2
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨L, hLB, hL⟩ := rivoal_moment_limit ν f hf B hB hνpos
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
  have hr := rivoal_factorial_ratio_limit s (by dsimp [s]; omega)
  refine ⟨((s : ℝ) ^ s) * L, (hr.mul hL).congr ?_, ?_⟩
  · intro n
    have hInt_pos : 0 ≤ ∫ x, f x ^ n ∂ν := by
      apply integral_nonneg_of_ae
      filter_upwards [hb] with x hx using pow_nonneg hx.1 n
    have hInt : (∫ x in rivoalCube a, rivoalIntegrand a r n 1 x) =
        ((∫ x, f x ^ n ∂ν : ℝ) : ℂ) := by
      simp_rw [rivoal_integrand_as_real, integral_complex_ofReal]
      congr 1
      rw [show ν = μ.withDensity w from rfl,
        integral_withDensity_eq_integral_toReal_smul hw (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
      simp only [w, f, ENNReal.toReal_ofReal (hw0 _), smul_eq_mul, μ]
    have hSeries := prove_claim_10 a r n 1 ar (by simp)
    rw [hInt, one_zpow, mul_one] at hSeries
    rw [hSeries, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hInt_pos, Real.mul_rpow (by positivity) hInt_pos]
    simp only [one_div, s]
  · calc
      _ ≤ (s : ℝ) ^ s * B := mul_le_mul_of_nonneg_left hLB (by positivity)
      _ = _ := by unfold s B; push_cast; ring

open Finset

theorem rivoal_multinomial_bound (p q u v : ℕ) :
    ((p * u + q * v).factorial : ℝ) / ((u.factorial : ℝ) ^ p * (v.factorial : ℝ) ^ q) ≤
      ((p + q : ℕ) : ℝ) ^ (p * u + q * v) := by
  let s := Finset.range (p + q)
  let k (i : ℕ) := if i < p then u else if i < p + q then v else 0
  have hsum : ∑ i ∈ s, k i = p * u + q * v := by
    unfold s
    rw [Finset.sum_range_add]
    have he₁ : ∑ i ∈ range p, k i = ∑ _ ∈ range p, u := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [k, mem_range.mp hi]
    have he₂ : ∑ i ∈ range q, k (p + i) = ∑ _ ∈ range q, v := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [k, show ¬p + i < p by omega, Nat.add_lt_add_left (mem_range.mp hi) p]
    simp [he₁, he₂]
  have hprod : ∏ i ∈ s, (k i).factorial = u.factorial ^ p * v.factorial ^ q := by
    unfold s
    rw [Finset.prod_range_add]
    have he₁ : ∏ i ∈ range p, (k i).factorial = ∏ _ ∈ range p, u.factorial := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [k, mem_range.mp hi]
    have he₂ : ∏ i ∈ range q, (k (p + i)).factorial = ∏ _ ∈ range q, v.factorial := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [k, show ¬p + i < p by omega, Nat.add_lt_add_left (mem_range.mp hi) p]
    simp [he₁, he₂]
  have hpart := Nat.multinomial_spec s k
  rw [hsum, hprod] at hpart
  have hcount : Nat.multinomial s k ≤ (p + q) ^ (p * u + q * v) := by
    have hm : k ∈ Finset.piAntidiag s (p * u + q * v) := by
      rw [Finset.mem_piAntidiag]
      refine ⟨hsum, ?_⟩
      intro i hi
      apply Finset.mem_range.2
      by_contra h
      exact hi (by simp [k, h, show ¬i < p by omega])
    have hpow := Finset.sum_pow_eq_sum_piAntidiag s (fun _ => (1 : ℕ)) (p * u + q * v)
    simp [s] at hpow
    rw [hpow]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
  have hfac (n : ℕ) : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hexact : ((p * u + q * v).factorial : ℝ) / ((u.factorial : ℝ) ^ p * (v.factorial : ℝ) ^ q) =
      Nat.multinomial s k := by
    apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ (hfac u).ne') (pow_ne_zero _ (hfac v).ne'))).2
    exact_mod_cast (by simpa only [mul_comm] using hpart.symm :
      (p * u + q * v).factorial = Nat.multinomial s k * (u.factorial ^ p * v.factorial ^ q))
  rw [hexact]
  exact_mod_cast hcount

theorem rivoal_factorial_weight {a r n j : ℕ} (ar : admissibleRivoal a r) (hj : j ≤ n) :
    (n.factorial : ℝ) ^ (a - 2 * r) * ((r * n + j).factorial : ℝ) *
      ((r * n + (n - j)).factorial : ℝ) /
      (((j.factorial : ℝ) * ((n - j).factorial : ℝ)) ^ (a + 1)) ≤
      (2 : ℝ) ^ ((a - 2 * r) * n) * (2 * (r : ℝ) + 1) ^ ((2 * r + 1) * n) := by
  let k := n - j
  have hn : j + k = n := Nat.add_sub_of_le hj
  have hprod : (j.factorial : ℝ) * (k.factorial : ℝ) ≠ 0 := by
    have hf (x : ℕ) : (x.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero x
    exact mul_ne_zero (hf _) (hf _)
  have hchoose : (n.factorial : ℝ) / ((j.factorial : ℝ) * (k.factorial : ℝ)) = (n.choose j : ℝ) := by
    apply (div_eq_iff hprod).2
    exact_mod_cast (by simpa only [Nat.mul_assoc] using (Nat.choose_mul_factorial_mul_factorial hj).symm :
      n.factorial = n.choose j * (j.factorial * (n - j).factorial))
  have hchooseBound : (n.choose j : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_two_pow n j
  have h₁ : (r + 1) * j + r * k = r * n + j := by nlinarith [congrArg (r * ·) hn]
  have h₂ : r * j + (r + 1) * k = r * n + k := by nlinarith [congrArg (r * ·) hn]
  have hs : r + 1 + r = 2 * r + 1 := by omega
  have hm₁ := rivoal_multinomial_bound (r + 1) r j k
  have hm₂ := rivoal_multinomial_bound r (r + 1) j k
  rw [h₁, hs] at hm₁
  rw [h₂, show r + (r + 1) = 2 * r + 1 by omega] at hm₂
  let U : ℝ := ((r * n + j).factorial : ℝ) / ((j.factorial : ℝ) ^ (r + 1) * (k.factorial : ℝ) ^ r)
  let V : ℝ := ((r * n + k).factorial : ℝ) / ((j.factorial : ℝ) ^ r * (k.factorial : ℝ) ^ (r + 1))
  have hUa : 0 ≤ U := by unfold U; positivity
  have hVa : 0 ≤ V := by unfold V; positivity
  have hsplit : a + 1 = (a - 2 * r) + (r + 1) + r := by have := ar.2; omega
  have hp (m : ℕ) : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have halg : (n.factorial : ℝ) ^ (a - 2 * r) * ((r * n + j).factorial : ℝ) *
        ((r * n + k).factorial : ℝ) / (((j.factorial : ℝ) * (k.factorial : ℝ)) ^ (a + 1)) =
      ((n.factorial : ℝ) / ((j.factorial : ℝ) * (k.factorial : ℝ))) ^ (a - 2 * r) * U * V := by
    unfold U V
    rw [hsplit]
    simp only [pow_add, mul_pow, div_pow, pow_succ]
    field_simp [hp]
  change (n.factorial : ℝ) ^ (a - 2 * r) * ((r * n + j).factorial : ℝ) *
      ((r * n + k).factorial : ℝ) / (((j.factorial : ℝ) * (k.factorial : ℝ)) ^ (a + 1)) ≤ _
  rw [halg, hchoose]
  have he : (r * n + j) + (r * n + k) = (2 * r + 1) * n := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.two_mul]
    omega
  calc
    _ ≤ ((2 : ℝ) ^ n) ^ (a - 2 * r) *
        (((2 * r + 1 : ℕ) : ℝ) ^ (r * n + j)) * (((2 * r + 1 : ℕ) : ℝ) ^ (r * n + k)) := by
      apply mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hchooseBound _) hm₁ hUa (by positivity)) hm₂
        hVa (by positivity)
    _ = _ := by
      rw [mul_assoc, ← pow_add, he, ← pow_mul, mul_comm n (a - 2 * r)]
      push_cast
      rfl

theorem rivoal_half_product (n : ℕ) :
    (n.factorial : ℝ) / ((n : ℝ) + 1) ≤ ∏ i ∈ range n, ((i : ℝ) + 1 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
      have pos₁ : 0 < (n : ℝ) + 1 := by positivity
      have pos₂ : 0 < (n : ℝ) + 1 + 1 := by positivity
      apply (div_le_iff₀ pos₂).2
      have hfac : 0 ≤ (n.factorial : ℝ) := by positivity
      have hm : ((n : ℝ) + 1) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1 / 2) * ((n : ℝ) + 1 + 1) := by
        nlinarith [show (0 : ℝ) ≤ n by positivity]
      have h := mul_le_mul_of_nonneg_right hm hfac
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply (le_div_iff₀ pos₁).2
      convert h using 1 <;> ring

theorem rivoal_displaced_factor {k j : ℕ} (u : ℂ) (hu : ‖u‖ ≤ (1 / 2 : ℝ)) :
    |(k : ℝ) - j| - 1 / 2 ≤ ‖(k : ℂ) - j + u‖ := by
  have ht := norm_sub_le (((k : ℂ) - j) + u) u
  rw [add_sub_cancel_right] at ht
  have hh : ‖(k : ℂ) - j‖ = |(k : ℝ) - j| := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  linarith

theorem rivoal_half_erased (j n : ℕ) (hj : j ≤ n) :
    (∏ k ∈ (range (n + 1)).erase j, (|(k : ℝ) - j| - 1 / 2)) =
      (∏ i ∈ range j, ((i : ℝ) + 1 / 2)) *
        (∏ i ∈ range (n - j), ((i : ℝ) + 1 / 2)) := by
  let g (k : ℕ) := if k = j then (1 : ℝ) else |(k : ℝ) - j| - 1 / 2
  have h₁ : (∏ k ∈ (range (n + 1)).erase j, (|(k : ℝ) - j| - 1 / 2)) =
      (∏ k ∈ range (n + 1), g k) := by
    rw [← Finset.prod_erase_mul _ g (mem_range.mpr (by omega : j < n + 1))]
    simp only [g, ite_true, mul_one]
    exact Finset.prod_congr rfl (fun k hk => by simp [(Finset.mem_erase.mp hk).1])
  have hsum : n + 1 = j + (n - j + 1) := by omega
  rw [h₁, hsum, Finset.prod_range_add]
  congr 1
  · rw [← Finset.prod_range_reflect g j]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hindex : i + (j - 1 - i) + 1 = j := by omega
    have hcast : (i : ℝ) + ((j - 1 - i : ℕ) : ℝ) + 1 = j := by exact_mod_cast hindex
    simp only [g, ite_eq_right (by omega : j - 1 - i ≠ j)]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [Finset.prod_range_succ']
    simp only [g, add_zero, ite_true, mul_one]
    apply Finset.prod_congr rfl
    intro i hi
    rw [ite_eq_right (by omega : j + (i + 1) ≠ j)]
    push_cast
    rw [abs_of_nonneg (by linarith [show (0 : ℝ) ≤ i by positivity])]
    ring

theorem rivoal_rising_cauchy_upper (m k : ℕ) (u : ℂ) (hu : ‖u‖ ≤ (1 / 2 : ℝ)) :
    ‖rising ((m : ℂ) + 1 + u) k‖ ≤ ((m + k + 1).factorial : ℝ) / (m.factorial : ℝ) := by
  unfold rising
  rw [norm_prod]
  have hcomp : ∏ i ∈ range k, ‖((m : ℂ) + 1 + u) + i‖ ≤
      ∏ i ∈ range k, ((m : ℝ) + 2 + i) := by
    apply Finset.prod_le_prod₀ (fun i hi => norm_nonneg _)
    intro i hi
    have h := norm_add_le ((m : ℂ) + 1 + i) u
    have hnorm : ‖(m : ℂ) + 1 + i‖ = (m : ℝ) + 1 + i := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_natCast,
        ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm] at h
    have heq : ((m : ℂ) + 1 + u) + i = (m : ℂ) + 1 + i + u := by ring
    rw [heq]
    linarith
  refine hcomp.trans ?_
  have hfac (n : ℕ) : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hexact : ∏ i ∈ range k, ((m : ℝ) + 2 + i) =
      ((m + k + 1).factorial : ℝ) / ((m + 1).factorial : ℝ) := by
    have hh : rising ((m : ℂ) + 2) k = ((m + k + 1).factorial : ℂ) / ((m + 1).factorial : ℂ) := by
      convert rivoal_rising_factorial (m + 1) k using 2 <;> push_cast <;> ring
    have heq : rising ((m : ℂ) + 2) k = ((∏ i ∈ range k, ((m : ℝ) + 2 + i) : ℝ) : ℂ) := by
      unfold rising
      push_cast
      rfl
    apply Complex.ofReal_injective
    calc
      _ = rising ((m : ℂ) + 2) k := heq.symm
      _ = _ := by rw [hh]; push_cast; rfl
  rw [hexact]
  apply div_le_div_of_nonneg_left (hfac _).le (hfac _)
  exact_mod_cast Nat.factorial_le (Nat.le_succ m)

theorem rivoal_rising_reflect (t : ℂ) (m : ℕ) :
    rising t m = (-1 : ℂ) ^ m * rising (1 - t - m) m := by
  unfold rising
  have hpow : (∏ _ ∈ range m, (-1 : ℂ)) = (-1 : ℂ) ^ m := by simp
  rw [← Finset.prod_range_reflect (fun i : ℕ => t + (i : ℂ)) m, ← hpow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have h : m - 1 - i + i + 1 = m := by have := Finset.mem_range.mp hi; omega
  have hc : ((m - 1 - i : ℕ) : ℂ) + i + 1 = m := by exact_mod_cast h
  linear_combination hc

theorem rivoal_denominator_lower (a n j : ℕ) (hj : j ≤ n) (u : ℂ) (hu : ‖u‖ ≤ (1 / 2 : ℝ)) :
    (((j.factorial : ℝ) * ((n - j).factorial : ℝ)) / ((n : ℝ) + 1) ^ 2) ^ a ≤
      ‖∏ k ∈ (range (n + 1)).erase j, (((k : ℂ) - j + u) ^ a)‖ := by
  let S := (range (n + 1)).erase j
  have hlower : ∀ k ∈ S, 0 ≤ |(k : ℝ) - j| - 1 / 2 := by
    intro k hk
    have hneq := (Finset.mem_erase.mp hk).1
    rcases lt_or_gt_of_ne hneq with hl | hg
    · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hl
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hg
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [norm_prod]
  simp_rw [norm_pow]
  rw [Finset.prod_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hprod := Finset.prod_le_prod₀ hlower (fun k hk => rivoal_displaced_factor u hu)
  rw [show S = (range (n + 1)).erase j from rfl, rivoal_half_erased j n hj] at hprod
  refine le_trans ?_ (le_trans (mul_le_mul (rivoal_half_product j) (rivoal_half_product (n - j))
    (by positivity) (by positivity)) hprod)
  rw [div_mul_div_comm]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [pow_two]
  exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ hj) (by exact_mod_cast Nat.succ_le_succ (Nat.sub_le n j))
    (by positivity) (by positivity)

noncomputable def rivoalCoeffBase (a r : ℕ) : ℝ :=
  (2 : ℝ) ^ (a - 2 * r) * (2 * (r : ℝ) + 1) ^ (2 * r + 1)

theorem rivoal_cancelled_rational_bound {a r n j : ℕ} (ar : admissibleRivoal a r) (hj : j ≤ n)
    (u : ℂ) (hu : ‖u‖ ≤ (1 / 2 : ℝ)) :
    ‖rivoalNumerator a r n (u - (j + 1 : ℕ)) /
      (∏ k ∈ (range (n + 1)).erase j, ((u - (j + 1 : ℕ) + k + 1) ^ a))‖ ≤
      ((r : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (2 * a + 2) * (rivoalCoeffBase a r) ^ n := by
  let k := n - j
  let D : ℝ := (j.factorial : ℝ) * (k.factorial : ℝ)
  let L : ℝ := ((n : ℝ) + 1) ^ 2
  let A : ℝ := (r : ℝ) + 1
  let Q : ℝ := A * ((n : ℝ) + 1)
  let t : ℂ := u - (j + 1 : ℕ)
  have hf (m : ℕ) : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hDen : (D / L) ^ a ≤ ‖∏ i ∈ (range (n + 1)).erase j, ((t + i + 1) ^ a)‖ := by
    have hfun (i : ℕ) : t + i + 1 = (i : ℂ) - j + u := by unfold t; push_cast; ring
    simp_rw [hfun]
    exact rivoal_denominator_lower a n j hj u hu
  have hd : 0 < (D / L) ^ a := by unfold D L; positivity
  have hm : ∀ m ≤ n, ‖rising ((m : ℂ) + 1 + u) (r * n)‖ ≤
      Q * ((r * n + m).factorial : ℝ) / (m.factorial : ℝ) := by
    intro m hm
    refine (rivoal_rising_cauchy_upper m (r * n) u hu).trans ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_comm m (r * n)]
    apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hf _).le) (hf _).le
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    unfold Q A
    push_cast
    nlinarith
  have hleft : ‖rising (t - ((r * n : ℕ) : ℂ) + 1) (r * n)‖ ≤
      Q * ((r * n + j).factorial : ℝ) / (j.factorial : ℝ) := by
    rw [rivoal_rising_reflect, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have heq : 1 - (t - ((r * n : ℕ) : ℂ) + 1) - (r * n : ℕ) = (j : ℂ) + 1 + (-u) := by
      unfold t
      push_cast
      ring
    rw [heq]
    have h := rivoal_rising_cauchy_upper j (r * n) (-u) (by rwa [norm_neg])
    refine h.trans ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_comm j (r * n)]
    apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hf _).le) (hf _).le
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    unfold Q A
    push_cast
    nlinarith
  have hright : ‖rising (t + n + 2) (r * n)‖ ≤
      Q * ((r * n + k).factorial : ℝ) / (k.factorial : ℝ) := by
    have hk : (k : ℂ) + j = n := by
      exact_mod_cast (Nat.sub_add_cancel hj : n - j + j = n)
    have heq : t + n + 2 = (k : ℂ) + 1 + u := by
      unfold t
      push_cast
      linear_combination -hk
    rw [heq]
    exact hm k (Nat.sub_le n j)
  let F : ℝ := ((r * n + j).factorial : ℝ) * ((r * n + k).factorial : ℝ)
  have hnum : ‖rivoalNumerator a r n t‖ ≤ (n.factorial : ℝ) ^ (a - 2 * r) * Q ^ 2 * (F / D) := by
    unfold rivoalNumerator
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    calc
      _ ≤ ((n.factorial : ℝ) ^ (a - 2 * r) * (Q * ((r * n + j).factorial : ℝ) / j.factorial)) *
          (Q * ((r * n + k).factorial : ℝ) / k.factorial) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hleft (by positivity)) hright (by positivity)
        positivity
      _ = _ := by unfold D F; ring
  change ‖rivoalNumerator a r n t / (∏ i ∈ (range (n + 1)).erase j, ((t + i + 1) ^ a))‖ ≤ _
  rw [norm_div]
  refine le_trans (div_le_div₀ (by positivity) hnum hd hDen) ?_
  have hℓ : ((n.factorial : ℝ) ^ (a - 2 * r) * Q ^ 2 * (F / D)) / ((D / L) ^ a) =
      Q ^ 2 * L ^ a * ((n.factorial : ℝ) ^ (a - 2 * r) * F / D ^ (a + 1)) := by
    have hD : D ≠ 0 := by unfold D; positivity
    have hL : L ≠ 0 := by unfold L; positivity
    rw [div_pow, pow_succ _ a]
    field_simp [hD, hL]
  rw [hℓ]
  have he : (n.factorial : ℝ) ^ (a - 2 * r) * F = (n.factorial : ℝ) ^ (a - 2 * r) *
      ((r * n + j).factorial : ℝ) * ((r * n + k).factorial : ℝ) := by unfold F; ring
  rw [he]
  have hc := mul_le_mul_of_nonneg_left (rivoal_factorial_weight ar hj) (show 0 ≤ Q ^ 2 * L ^ a by positivity)
  apply hc.trans_eq
  unfold Q L A rivoalCoeffBase
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  ring

noncomputable def rivoalCoeffEnvelope (a r n : ℕ) : ℝ :=
  (2 : ℝ) ^ a * ((r : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (2 * a + 2) * (rivoalCoeffBase a r) ^ n

theorem rivoal_coeff_cauchy {a r n i j : ℕ} (ar : admissibleRivoal a r) (hj : j ≤ n) :
    ‖rivoalCoeff a r n i j‖ ≤ rivoalCoeffEnvelope a r n := by
  let c : ℂ := -(j + 1 : ℕ)
  let N := rivoalNumerator a r n
  let D (t : ℂ) := ∏ k ∈ (range (n + 1)).erase j, ((t + k + 1) ^ a)
  let F (t : ℂ) := N t / D t
  let C : ℝ := ((r : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (2 * a + 2) * (rivoalCoeffBase a r) ^ n
  have hC : 0 ≤ C := by unfold C rivoalCoeffBase; positivity
  have hD (z : ℂ) (hz : z ∈ Metric.closedBall c (1 / 2)) : D z ≠ 0 := by
    let u := z - c
    have hu : ‖u‖ ≤ (1 / 2 : ℝ) := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hx := rivoal_denominator_lower a n j hj u hu
    have heq : (∏ k ∈ (range (n + 1)).erase j, ((k : ℂ) - j + u) ^ a) = D z := by
      unfold D
      apply Finset.prod_congr rfl
      intro k hk
      congr 1
      unfold u c
      push_cast
      ring
    rw [heq] at hx
    have hp : 0 < (((j.factorial : ℝ) * ((n - j).factorial : ℝ)) / ((n : ℝ) + 1) ^ 2) ^ a := by
      positivity
    exact norm_ne_zero_iff.mp (hp.trans_le hx).ne'
  have hdiff : DiffContOnCl ℂ F (Metric.ball c (1 / 2)) := by
    apply DifferentiableOn.diffContOnCl
    apply DifferentiableOn.div
    · have h : Differentiable ℂ N := by unfold N rivoalNumerator rising; fun_prop
      exact h.differentiableOn
    · have h : Differentiable ℂ D := by unfold D; fun_prop
      exact h.differentiableOn
    · exact fun z hz => hD z (Metric.closure_ball_subset_closedBall hz)
  have hball (z : ℂ) (hz : z ∈ Metric.sphere c (1 / 2)) : ‖F z‖ ≤ C := by
    have hu : ‖z - c‖ ≤ (1 / 2 : ℝ) := by
      have hh := Metric.mem_sphere.mp hz
      rw [dist_eq_norm] at hh
      exact hh.le
    have h := rivoal_cancelled_rational_bound ar hj (z - c) hu
    have heq : z - c - ((j + 1 : ℕ) : ℂ) = z := by unfold c; ring
    rw [heq] at h
    exact h
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (a - i) (by norm_num) hdiff hball
  have hfac : 0 < ((a - i).factorial : ℝ) := by positivity
  have hcent : c = -((j : ℂ) + 1) := by unfold c; push_cast; rfl
  unfold rivoalCoeff
  rw [← hcent, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hfac).2
  change ‖iteratedDeriv (a - i) F c‖ ≤ rivoalCoeffEnvelope a r n * (a - i).factorial
  calc
    _ ≤ ((a - i).factorial : ℝ) * C / (1 / 2 : ℝ) ^ (a - i) := h
    _ = C * (2 : ℝ) ^ (a - i) * ((a - i).factorial : ℝ) := by
      rw [one_div, inv_pow, div_inv_eq_mul]
      ring
    _ ≤ C * (2 : ℝ) ^ a * ((a - i).factorial : ℝ) := by
      have hh : (2 : ℝ) ^ (a - i) ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) (Nat.sub_le a i)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC) hfac.le
    _ = _ := by unfold rivoalCoeffEnvelope C; ring

theorem rivoal_polynomial_cauchy {a r n i : ℕ} (ar : admissibleRivoal a r) :
    ‖rivoalP a r n i 1‖ ≤ ((a : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 * rivoalCoeffEnvelope a r n := by
  let C := rivoalCoeffEnvelope a r n
  have hC : 0 ≤ C := by unfold C rivoalCoeffEnvelope rivoalCoeffBase; positivity
  by_cases hi : i = 0
  · subst i
    unfold rivoalP
    rw [ite_eq_left rfl, norm_neg]
    simp only [one_pow]
    refine (norm_sum_le _ _).trans <| (sum_le_sum (fun l hl => norm_sum_le _ _)).trans ?_
    have hbound (l j : ℕ) (hj : j < n) :
        ‖rivoalCoeff a r n (l + 1) (j + 1) *
          ∑ k ∈ range (j + 1), (1 : ℂ) / ((k : ℂ) + 1) ^ (l + 1)‖ ≤ ((n : ℝ) + 1) * C := by
      rw [norm_mul]
      have hz : ‖∑ k ∈ range (j + 1), (1 : ℂ) / ((k : ℂ) + 1) ^ (l + 1)‖ ≤ (n : ℝ) + 1 := by
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _ ∈ range (j + 1), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro k hk
            have he : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
            rw [he, norm_div, norm_one, norm_pow, Complex.norm_natCast, one_div]
            exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast Nat.succ_pos k))
          _ ≤ _ := by simp; exact_mod_cast hj.le
      rw [mul_comm ((n : ℝ) + 1) C]
      exact mul_le_mul (rivoal_coeff_cauchy ar (by omega : j + 1 ≤ n)) hz (norm_nonneg _) hC
    calc
      _ ≤ ∑ _ ∈ range a, ∑ _ ∈ range n, ((n : ℝ) + 1) * C := by
        apply Finset.sum_le_sum
        intro l hl
        exact Finset.sum_le_sum (fun j hj => hbound l j (mem_range.mp hj))
      _ ≤ _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        have h : (a : ℝ) * n * ((n : ℝ) + 1) ≤ ((a : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 := by
          nlinarith [show (0 : ℝ) ≤ a by positivity, show (0 : ℝ) ≤ n by positivity]
        convert (mul_le_mul_of_nonneg_right h hC) using 1 <;> ring
  · unfold rivoalP
    rw [ite_eq_right hi]
    simp only [one_pow, mul_one]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range (n + 1), C :=
        Finset.sum_le_sum (fun j hj => rivoal_coeff_cauchy ar (by have := mem_range.mp hj; omega))
      _ ≤ _ := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        apply mul_le_mul_of_nonneg_right _ hC
        nlinarith [show (0 : ℝ) ≤ a by positivity, show (0 : ℝ) ≤ n by positivity]

theorem prove_claim_12 : claim_12 := by
  intro a r i ar hi ε hε
  let B := rivoalCoeffBase a r
  let H := ((a : ℝ) + 1) * (2 : ℝ) ^ a * ((r : ℝ) + 1) ^ 2
  let d := 2 * a + 4
  have hB : 0 < B := by unfold B rivoalCoeffBase; positivity
  have hH : 0 < H := by unfold H; positivity
  have hpoly (n : ℕ) : ‖rivoalP a r n i 1‖ ≤ H * ((n : ℝ) + 1) ^ d * B ^ n := by
    refine (rivoal_polynomial_cauchy ar).trans_eq ?_
    unfold H d B rivoalCoeffEnvelope
    rw [show 2 * a + 4 = 2 + (2 * a + 2) by omega, pow_add]
    ring
  have hp : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ ((d : ℝ) / n)) atTop (𝓝 1) := by
    have h := (rivoal_log_affine 1 1 zero_lt_one).const_mul (d : ℝ)
    simp only [one_mul, mul_zero] at h
    have he := Real.continuous_exp.continuousAt.tendsto.comp h
    rw [Real.exp_zero] at he
    refine he.congr fun n => ?_
    change Real.exp ((d : ℝ) * (Real.log ((n : ℝ) + 1) / n)) = _
    rw [Real.rpow_def_of_pos (by positivity)]
    congr 1
    ring
  have h := ((rivoal_nthRoot_const_limit H hH).mul hp).mul_const B
  simp only [one_mul] at h
  have he : B < B + ε := lt_add_of_pos_right _ hε
  filter_upwards [eventually_gt_atTop (0 : ℕ), h.eventually_lt_const he] with n hn hsmall
  have hnorm := Real.rpow_le_rpow (norm_nonneg _) (hpoly n) (inv_nonneg.2 (Nat.cast_nonneg n))
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hH.le (by positivity),
    Real.pow_rpow_inv_natCast hB.le hn.ne'] at hnorm
  have heq : (((n : ℝ) + 1) ^ d) ^ ((n : ℝ)⁻¹) = ((n : ℝ) + 1) ^ ((d : ℝ) / n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv]
  rw [heq] at hnorm
  simpa only [one_div, B, rivoalCoeffBase] using hnorm.trans hsmall.le

open Filter
open scoped Topology
open Set Submodule

noncomputable def oddZetaValue (n : ℕ) : ℝ :=
  ∑' k : ℕ, (((k : ℝ) + 1) ^ (2 * n + 1))⁻¹

noncomputable def oddZetaSpan (n : ℕ) : Submodule ℚ ℝ :=
  span ℚ (insert 1 (oddZetaValue '' Set.Icc 1 n))

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N < n →
    (1 - ε) / (1 + Real.log 2) * Real.log n ≤
      (Module.finrank ℚ (oddZetaSpan n) : ℝ)

def irrationalOddValues : Set ℝ :=
  {x | Irrational x ∧ ∃ n : ℕ, 1 ≤ n ∧ oddZetaValue n = x}

def claim_2 : Prop :=
  claim_1 → irrationalOddValues.Infinite

theorem prove_claim_2 : claim_2 := by
  classical
  intro growing hfinite
  let S : Set ℝ := insert 1 irrationalOddValues
  have hS : S.Finite := hfinite.insert 1
  letI : Fintype S := hS.fintype
  let W := span ℚ S
  haveI : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ hS
  have subspaceBound : ∀ n, oddZetaSpan n ≤ W := by
    intro n
    rw [oddZetaSpan, span_le]
    rintro x (hx | ⟨j, hj, rfl⟩)
    · exact subset_span (Set.mem_insert_iff.mpr (Or.inl hx))
    · by_cases hi : Irrational (oddZetaValue j)
      · exact subset_span (Set.mem_insert_of_mem _ ⟨hi, j, hj.1, rfl⟩)
      · obtain ⟨q, hq⟩ := not_not.mp hi
        have hone : (1 : ℝ) ∈ W := subset_span (Set.mem_insert _ _)
        have hmem := W.smul_mem q hone
        simpa [Algebra.smul_def, hq] using hmem
  obtain ⟨N, hN⟩ := growing (1/2) (by norm_num)
  let c : ℝ := (1 - 1/2) / (1 + Real.log 2)
  have hc : 0 < c := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp [c]
    exact div_pos (by norm_num) (by linarith)
  have hInf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have large : ∀ᶠ n : ℕ in atTop, ((Module.finrank ℚ W : ℝ) + 1) / c ≤ Real.log n :=
    (tendsto_atTop.1 hInf) _
  obtain ⟨n, hn, hlarge⟩ := (large.and (eventually_gt_atTop N)).exists
  have hlow : c * Real.log n ≤ (Module.finrank ℚ (oddZetaSpan n) : ℝ) := hN n hlarge
  have hu : (Module.finrank ℚ (oddZetaSpan n) : ℝ) ≤ (Module.finrank ℚ W : ℝ) :=
    Nat.cast_le.mpr (Submodule.finrank_mono (subspaceBound n))
  have hv := (div_le_iff₀ hc).mp hn
  linarith only [hlow, hu, hv, mul_comm c (Real.log n)]

/-!
# Irrationality of `log 2`

A self-contained Hermite-style proof that `Real.log 2` is irrational.  This closes the
degenerate subcase `c₂ = c₃ = 0` of the four-number theorem (the linear form reduces to
`q₀ + q₁ log 2`).

If `log 2 = a / b` with `a, b ≥ 1`, then `exp a = 2 ^ b` is an integer.  With
`p_n(x) = xⁿ (1 - x)ⁿ` and `G = ∑_{k ≤ 2n} (-1)ᵏ a^{2n-k} p_n^{(k)}` one has
`a G + G' = a^{2n+1} p_n`, hence

  `∫₀¹ e^{a x} a^{2n+1} p_n(x) dx = e^a G(1) - G(0)`,

an integer divisible by `n!`, positive, and at most `e^a a^{2n+1} 4^{-n}`; impossible for
large `n`.
-/

-- Adapted from June Yoo, Log2Irrational.lean, under Apache-2.0.
-- Source blob 91384c74de91607fe3d50126f195270de0a3d23d in hodori0719/linear-independence-log2-pi2.
-- Adaptations for this audit replace module headers and specify the imports.
open Polynomial Filter Topology



/-- `p_n = Xⁿ (1 - X)ⁿ` over `ℤ`. -/
noncomputable def hp (n : ℕ) : ℤ[X] := X ^ n * (1 - X) ^ n

lemma hp_comp (n : ℕ) : (hp n).comp (1 - X) = hp n := by
  simp [hp, mul_comm]

lemma hp_natDegree (n : ℕ) : (hp n).natDegree ≤ 2 * n := by
  unfold hp
  have h1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by
    rw [show (1 - X : ℤ[X]) = -X + 1 by ring]
    exact (natDegree_add_le _ _).trans (by simp)
  calc (X ^ n * (1 - X) ^ n : ℤ[X]).natDegree
      ≤ (X ^ n : ℤ[X]).natDegree + ((1 - X) ^ n : ℤ[X]).natDegree := natDegree_mul_le
    _ ≤ n + n * 1 := add_le_add (natDegree_X_pow_le n) (natDegree_pow_le_of_le n h1)
    _ = 2 * n := by ring

lemma dvd_eval_zero (n k : ℕ) :
    ((n.factorial : ℤ)) ∣ (derivative^[k] (hp n)).eval 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]
  rcases lt_or_ge k n with h | h
  · have : (hp n).coeff k = 0 := by
      unfold hp
      rw [coeff_X_pow_mul']
      simp [not_le.mpr h]
    simp [this]
  · exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_factorial h)) _

lemma eval_one_eq (n k : ℕ) :
    (derivative^[k] (hp n)).eval 1 = (-1) ^ k * (derivative^[k] (hp n)).eval 0 := by
  have := iterate_derivative_comp_one_sub_X (hp n) k
  rw [hp_comp] at this
  conv_lhs => rw [this]
  simp [eval_comp]

lemma dvd_eval_one (n k : ℕ) :
    ((n.factorial : ℤ)) ∣ (derivative^[k] (hp n)).eval 1 := by
  rw [eval_one_eq]
  exact Dvd.dvd.mul_left (dvd_eval_zero n k) _

/-- The auxiliary polynomial `G`. -/
noncomputable def hG (a n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (2 * n + 1), C ((-1) ^ k * (a : ℤ) ^ (2 * n - k)) * derivative^[k] (hp n)

lemma hG_ode (a n : ℕ) :
    C (a : ℤ) * hG a n + derivative (hG a n) = C ((a : ℤ) ^ (2 * n + 1)) * hp n := by
  set t : ℕ → ℤ[X] := fun k =>
    C ((-1) ^ k * (a : ℤ) ^ (2 * n + 1 - k)) * derivative^[k] (hp n) with ht
  have h1 : C (a : ℤ) * hG a n = ∑ k ∈ Finset.range (2 * n + 1), t k := by
    unfold hG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [ht]
    rw [← mul_assoc, ← C_mul, show 2 * n + 1 - k = (2 * n - k) + 1 by omega, pow_succ]
    congr 2
    ring
  have h2 : derivative (hG a n) = -∑ k ∈ Finset.range (2 * n + 1), t (k + 1) := by
    unfold hG
    rw [derivative_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [ht, derivative_C_mul, Function.iterate_succ_apply']
    rw [show 2 * n + 1 - (k + 1) = 2 * n - k by omega, pow_succ, ← neg_mul, ← C_neg]
    congr 2
    ring
  rw [h1, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.sum_range_sub']
  have h3 : t (2 * n + 1) = 0 := by
    simp only [ht]
    rw [iterate_derivative_eq_zero (by have := hp_natDegree n; omega)]
    simp
  rw [h3, sub_zero]
  simp [ht]

lemma hG_eval_zero_dvd (a n : ℕ) : ((n.factorial : ℤ)) ∣ (hG a n).eval 0 := by
  unfold hG
  rw [eval_finsetSum]
  exact Finset.dvd_sum fun k _ => by
    rw [eval_mul, eval_C]
    exact Dvd.dvd.mul_left (dvd_eval_zero n k) _

lemma hG_eval_one_dvd (a n : ℕ) : ((n.factorial : ℤ)) ∣ (hG a n).eval 1 := by
  unfold hG
  rw [eval_finsetSum]
  exact Finset.dvd_sum fun k _ => by
    rw [eval_mul, eval_C]
    exact Dvd.dvd.mul_left (dvd_eval_one n k) _

/-- Real version of `p_n`. -/
lemma hp_eval_real (n : ℕ) (x : ℝ) :
    ((hp n).map (Int.castRingHom ℝ)).eval x = x ^ n * (1 - x) ^ n := by
  simp [hp]

theorem irrational_log_two : Irrational (Real.log 2) := by
  rintro ⟨q, hq⟩
  have hpos : (0 : ℝ) < q := by rw [hq]; exact Real.log_pos (by norm_num)
  have hqpos : 0 < q := by exact_mod_cast hpos
  set a : ℕ := q.num.toNat with ha_def
  set b : ℕ := q.den with hb_def
  have hnum : (q.num : ℤ) = (a : ℤ) := (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hqpos.le)).symm
  have hapos : 0 < a := by
    have : 0 < q.num := Rat.num_pos.mpr hqpos
    omega
  have hab : (a : ℝ) = b * Real.log 2 := by
    have h1 : (q : ℝ) * b = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    rw [hq] at h1
    rw [mul_comm, h1, hnum]
    push_cast
    rfl
  have hexp : Real.exp a = 2 ^ b := by
    rw [hab, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  -- the integral identity
  have key : ∀ n : ℕ, ∃ z : ℤ,
      ∫ x in (0 : ℝ)..1, Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n))
        = (n.factorial : ℝ) * z := by
    intro n
    set G : ℝ[X] := (hG a n).map (Int.castRingHom ℝ) with hGdef
    have hode : ∀ x : ℝ, (a : ℝ) * G.eval x + (derivative G).eval x
        = (a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n) := by
      intro x
      have := congrArg (fun P : ℤ[X] => (P.map (Int.castRingHom ℝ)).eval x) (hG_ode a n)
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul,
        eval_C] at this
      rw [← hp_eval_real, hGdef, derivative_map]
      simpa using this
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y => Real.exp (a * y) * G.eval y)
          (Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n))) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (a * y)) (Real.exp (a * x) * a) x := by
        have := ((hasDerivAt_id x).const_mul (a : ℝ)).exp
        simpa [mul_comm] using this
      have h2 := h1.mul (Polynomial.hasDerivAt G x)
      convert h2 using 1
      rw [← hode x]
      ring
    have hcont : Continuous fun x : ℝ =>
        Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable _ _)]
    simp only [mul_one, mul_zero, Real.exp_zero, one_mul]
    rw [hexp]
    obtain ⟨u, hu⟩ := hG_eval_one_dvd a n
    obtain ⟨v, hv⟩ := hG_eval_zero_dvd a n
    refine ⟨2 ^ b * u - v, ?_⟩
    have e1 : G.eval 1 = (((hG a n).eval 1 : ℤ) : ℝ) := by
      rw [hGdef, eval_one_map]; rfl
    have e0 : G.eval 0 = (((hG a n).eval 0 : ℤ) : ℝ) := by
      rw [hGdef, eval_zero_map]; rfl
    rw [e1, e0, hu, hv]
    push_cast
    ring
  -- positivity and upper bound
  have hlow : ∀ n : ℕ, 0 < ∫ x in (0 : ℝ)..1,
      Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n)) := by
    intro n
    have hcont : Continuous fun x : ℝ =>
        Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n)) := by
      fun_prop
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _)
      (fun x hx => ?_) (by norm_num)
    have h0 : 0 < x := hx.1
    have h1 : 0 < 1 - x := by linarith [hx.2]
    have ha' : (0 : ℝ) < a := by exact_mod_cast hapos
    positivity
  have hup : ∀ n : ℕ, ∫ x in (0 : ℝ)..1,
      Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n))
        ≤ Real.exp a * ((a : ℝ) ^ (2 * n + 1) * (1 / 4) ^ n) := by
    intro n
    have hcont : Continuous fun x : ℝ =>
        Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n)) := by
      fun_prop
    have hbound : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
        ‖Real.exp (a * x) * ((a : ℝ) ^ (2 * n + 1) * (x ^ n * (1 - x) ^ n))‖
          ≤ Real.exp a * ((a : ℝ) ^ (2 * n + 1) * (1 / 4) ^ n) := by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have h0 : 0 < x := hx.1
      have h1 : 0 ≤ 1 - x := by linarith [hx.2]
      have ha' : (0 : ℝ) ≤ a := by positivity
      have hx4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have hxx : x ^ n * (1 - x) ^ n ≤ (1 / 4) ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hx4 n
      have he : Real.exp (a * x) ≤ Real.exp a := by
        apply Real.exp_le_exp.mpr
        nlinarith [hx.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero, abs_one, mul_one] at this
    exact (Real.le_norm_self _).trans this
  -- contradiction for large n
  have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop ((a : ℝ) ^ 2 / 4)
  have hc : 0 < Real.exp a * a := by
    have : (0 : ℝ) < a := by exact_mod_cast hapos
    positivity
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (Real.exp a * a) by
    positivity))).exists
  obtain ⟨z, hz⟩ := key n
  have hpos' := hlow n
  rw [hz] at hpos'
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hz1 : (1 : ℝ) ≤ z := by
    have : (0 : ℝ) < z := by
      by_contra h
      push Not at h
      nlinarith
    have : (0 : ℤ) < z := by exact_mod_cast this
    exact_mod_cast this
  have h3 := hup n
  rw [hz] at h3
  have h4 : (n.factorial : ℝ) ≤ Real.exp a * ((a : ℝ) ^ (2 * n + 1) * (1 / 4) ^ n) := by
    nlinarith
  have h5 : Real.exp a * ((a : ℝ) ^ (2 * n + 1) * (1 / 4) ^ n)
      = (Real.exp a * a) * (((a : ℝ) ^ 2 / 4) ^ n) := by
    rw [div_pow, div_pow, pow_succ, pow_mul, one_pow]
    ring
  rw [h5] at h4
  rw [lt_div_iff₀ hc] at hn
  rw [div_mul_eq_mul_div, div_lt_iff₀ hfac] at hn
  linarith

theorem prove_claim_5 : claim_5 := by
  intro a ha
  exact ⟨Real.log 2, Set.mem_insert _ _, irrational_log_two⟩

end Audit.A4011
