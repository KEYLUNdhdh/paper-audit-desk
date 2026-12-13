import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false

namespace Audit.A2892

noncomputable def mxBes (x : ℝ) : ℝ := Real.sqrt (2/(Real.pi*x))*Real.sinh x

def claim_65 : Prop := ∀ x : ℝ, 0 < x → x < 1 →
  |mxBes x - Real.sqrt (2*x/Real.pi)| ≤ 1/5 * Real.sqrt (2*x^5/Real.pi)
def claim_66 : Prop := ∀ x : ℝ, 0 < x →
  |mxBes x| < Real.exp x / Real.sqrt (2*Real.pi*x)

theorem mxSinh (x : ℝ) (hx : 0 < x) (hy : x < 1) : Real.sinh x - x ≤ x^3 / 5 := by
  have hp := Real.exp_bound (x:=x) (n:=5) (by rw [abs_of_pos hx]; exact hy.le) (by decide)
  have hn := Real.exp_bound (x:=-x) (n:=5) (by rw [abs_neg,abs_of_pos hx]; exact hy.le) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_of_pos hx,abs_neg] at hp hn
  have hpow : x^5 ≤ x^3 := pow_le_pow_of_le_one hx.le hy.le (by decide)
  rw [Real.sinh_eq]
  linarith [(abs_le.mp hp).2,(abs_le.mp hn).1,show 0 ≤ x^3 by positivity]

theorem prove_claim_65 : claim_65 := by
  intro x hx hx'
  have h1 : Real.sqrt (2*x/Real.pi) = Real.sqrt (2/(Real.pi*x))*x := by
    rw [show 2*x/Real.pi = 2/(Real.pi*x)*x^2 by field_simp, Real.sqrt_mul (by positivity),Real.sqrt_sq hx.le]
  have h2 : Real.sqrt (2*x^5/Real.pi) = Real.sqrt (2/(Real.pi*x))*x^3 := by
    rw [show 2*x^5/Real.pi = 2/(Real.pi*x)*(x^3)^2 by field_simp, Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  rw [mxBes,h1,h2,← mul_sub,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (Real.self_le_sinh_iff.mpr hx.le)))]
  convert mul_le_mul_of_nonneg_left (mxSinh x hx hx') (Real.sqrt_nonneg (2/(Real.pi*x))) using 1
  ring

theorem prove_claim_66 : claim_66 := by
  intro x hx
  rw [mxBes, abs_of_pos (mul_pos (by positivity) (Real.sinh_pos_iff.mpr hx)),lt_div_iff₀ (by positivity),mul_right_comm, ←Real.sqrt_mul (by positivity)]
  rw [show 2/(Real.pi*x)*(2*Real.pi*x) = 2^2 by field_simp,Real.sqrt_sq (by norm_num),Real.sinh_eq]
  linarith [Real.exp_pos (-x)]

def mxLogWithoutTheoremContext : Prop := ∀ k : ℕ, 0 < k → Real.log k < 12*(k:ℝ)^(1/12:ℝ)-12

theorem mxLogWithoutTheoremContextEvidence : ¬ mxLogWithoutTheoremContext := by
  intro h
  have h1 := h 1 (by decide)
  norm_num at h1
theorem mxLogWeak (k : ℝ) (hk : 0 < k) : Real.log k ≤ 12*k^(1/12:ℝ) - 12 := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk (1/12:ℝ))
  rw [Real.log_rpow hk] at h
  linarith

def claim_89 : Prop := ∀ D : ℤ, D < 0 →
  2.13*|(D:ℝ)|^(1/8:ℝ)*Real.log |(D:ℝ)| ≤ 120*(|(D:ℝ)|^(1/7:ℝ) - |(D:ℝ)|^(1/8:ℝ))
theorem mxMajor (x : ℝ) (hx : 1 ≤ x) :
    2.13*x^(1/8:ℝ)*Real.log x ≤ 120*(x^(1/7:ℝ) - x^(1/8:ℝ)) := by
  have hx' : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx' (1/56:ℝ))
  rw [Real.log_rpow hx'] at h
  have ht := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx'.le (1/8:ℝ))
  have hb := mul_nonneg (Real.rpow_nonneg hx'.le (1/8:ℝ)) (Real.log_nonneg hx)
  rw [show (1/7:ℝ) = 1/8 + 1/56 by norm_num, Real.rpow_add hx']
  linarith
theorem prove_claim_89 : claim_89 := by
  intro D hd
  apply mxMajor
  rw [abs_of_neg (show (D:ℝ) < 0 by exact_mod_cast hd)]
  exact_mod_cast (show 1 ≤ -D by omega)


noncomputable def mxE (u : ℝ) : ℂ :=
  Complex.exp (u * (2 * Real.pi * Complex.I))
noncomputable def mxSaw (i : ℤ) (j : ℕ) : ℝ :=
  if i % j = 0 then 0 else (↑(i % j) : ℝ) / j - 1/2
noncomputable def mxW (d : ℤ) (c : ℕ) : ℂ :=
  Complex.exp ((Real.pi * Complex.I) *
    (↑(∑ i ∈ Finset.range c, mxSaw (d * (i+1)) c * mxSaw (i+1) c) : ℂ))
noncomputable def mxS (k : ℤ) (n h c : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n*c),
    if Nat.Coprime (j+1) (n*c) then
      mxW (j+1) (n*c) ^ (-3:ℤ) * mxE (-(c:ℝ) * (j+1) / h) * mxE ((k:ℝ) * (j+1) / (n*c))
    else 0

noncomputable def mxRoot (k : ℤ) (n h c : ℕ) (signed : Bool) : ℂ :=
  -Complex.I * (Real.sqrt (n*c) : ℂ) / 2 *
    ∑ m ∈ Finset.range (4*n*c),
      if ((m:ℤ)^2 - (1-8*k+8*(c:ℤ)^2*(n:ℤ)/h)) % (8*(n:ℤ)*c) = 0 then
        (if signed then (-1:ℂ)^((m-1)/2) else 1) * mxE ((m:ℝ)/(4*n*c))
      else 0

def claim_13 : Prop := ∀ (c : ℕ), 0 < c → ∀ (k : ℤ) (n h : ℕ),
  0 < n → 0 < h → h ∣ n → mxS k n h c = mxRoot k n h c false

theorem mxE_int (x : ℤ) : mxE x = 1 := by
  unfold mxE
  simp [Complex.exp_int_mul_two_pi_mul_I]

theorem mxEneg1 : mxE (-1) = 1 := by simpa using mxE_int (-1)
theorem mxE1 : mxE 1 = 1 := by simpa using mxE_int 1
theorem mxE14 : mxE (1/4) = Complex.I := by
  unfold mxE
  push_cast
  convert Complex.exp_pi_div_two_mul_I using 2
  ring
theorem mxE34 : mxE (3/4) = -Complex.I := by
  unfold mxE
  push_cast
  rw [show (3:ℂ)/4*(2*Real.pi*Complex.I) = Real.pi / 2 * Complex.I + Real.pi * Complex.I by ring]
  rw [Complex.exp_add_pi_mul_I, Complex.exp_pi_div_two_mul_I]

theorem mxBasis : mxS 1 1 1 1 = 1 := by
  norm_num [mxS, mxW, mxSaw, mxEneg1, mxE1, Nat.Coprime, Nat.gcd]

theorem mxBothSigns : mxRoot 1 1 1 1 false = 0 ∧ mxRoot 1 1 1 1 true = 1 := by
  norm_num [mxRoot, Finset.sum_range_succ, mxE14, mxE34]
  all_goals ring_nf
  all_goals norm_num [Complex.I_sq]

theorem refute_claim_13 : ¬ claim_13 := by
  intro h
  have hh := h 1 (by decide) 1 1 1 (by decide) (by decide) (dvd_refl _)
  rw [mxBasis,mxBothSigns.1] at hh
  exact one_ne_zero hh

def mxUnrestrictedNaive : Prop := ∀ n h : ℕ, 0 < n → 0 < h → ∀ k : ℤ, 0 < k →
  ∀ c : ℕ, 0 < c → ‖mxS k n h c‖ ≤ 1


set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem mxThree : mxS 3 1 1 3 = (Real.sqrt 3 : ℂ) := by
  have h2 : mxE (-2) = 1 := by simpa using mxE_int (-2)
  have h3 : mxE 2 = 1 := by simpa using mxE_int 2
  norm_num [mxS, mxW, mxSaw, mxEneg1, mxE1, h2, h3, Nat.Coprime, Finset.sum_range_succ]
  have hu3 : mxE (-3) = 1 := by simpa using mxE_int (-3)
  have hu6 : mxE (-6) = 1 := by simpa using mxE_int (-6)
  rw [hu3,hu6,mul_one,mul_one]
  rw [← Complex.exp_nat_mul _ 3, ← Complex.exp_nat_mul _ 3, ← Complex.exp_neg, ← Complex.exp_neg]
  push_cast
  have hu : Complex.exp (-((Real.pi:ℂ)/6 * Complex.I)) + Complex.exp ((Real.pi:ℂ)/6 * Complex.I) = (Real.sqrt 3 : ℂ) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      show ((Real.pi:ℂ)/6) = ((Real.pi/6 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cos, Real.cos_pi_div_six]
    push_cast
    ring
  convert hu using 2 <;> ring

theorem mxUnrestrictedNaiveEvidence : ¬ mxUnrestrictedNaive := by
  intro h
  have hv := h 1 1 (by decide) (by decide) 3 (by decide) 3 (by decide)
  rw [mxThree, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hv
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]


def claim_72 : Prop := ∀ k : ℤ, ∀ n h c : ℕ, 0 < n → 0 < h → 0 < c → h ∣ n →
  mxS k n h c = mxS (k - (c:ℤ)^2*(n:ℤ)/h) n 1 c

theorem mxEadd (a b : ℝ) : mxE a * mxE b = mxE (a+b) := by
  unfold mxE
  rw [← Complex.exp_add, Complex.ofReal_add, add_mul]

theorem prove_claim_72 : claim_72 := by
  intro k n h c hn hh hc hn'
  unfold mxS
  apply Finset.sum_congr rfl
  intro j hj
  split
  · have hz : ((h:ℤ) ∣ (c:ℤ)^2*(n:ℤ)) := dvd_mul_of_dvd_right (by exact_mod_cast hn') _
    have hm : (↑((c:ℤ)^2*(n:ℤ)/h) : ℝ) * ↑h = (c:ℝ)^2 * n := by
      exact_mod_cast (Int.ediv_mul_cancel hz)
    have he : mxE (-(c:ℝ) * (j+1) / ↑(1:ℕ)) = 1 := by
      simpa using mxE_int (-(c:ℤ) * (j+1))
    rw [he, mul_one, mul_assoc, mxEadd]
    congr 2
    push_cast
    field_simp
    linear_combination hm
  · rfl


def mxLim (b : ℕ) (f : ℕ → ℂ) (z : ℂ) : Prop :=
  Filter.Tendsto (fun N => ∑ c ∈ Finset.Icc b N, f c) Filter.atTop (nhds z)
noncomputable def mxZTerm (k : ℤ) (n h c : ℕ) : ℂ :=
  mxS k n h c * (↑(((n:ℝ)*c)^(-3/2:ℝ)) : ℂ)
noncomputable def mxKR (k : ℤ) : ℝ := Real.sqrt (8*k-1)
noncomputable def mxTail (k : ℤ) (n h c : ℕ) : ℂ :=
  (↑(1 / ((n:ℝ)*c) * mxBes (Real.pi*mxKR k/(2*n*c))) : ℂ) * mxS k n h c
noncomputable def mxCut (n : ℕ) (k : ℤ) : ℝ := Real.pi/n * Real.sqrt (2*k-1)
noncomputable def mxEuler (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, ((p:ℝ)+1)/p
noncomputable def mxT3 (D n h : ℝ) : ℝ :=
  (6.124*n^(35/6:ℝ)*h^(47/6:ℝ) - 3.09*n^(23/4:ℝ)*h^(31/4:ℝ) +
   64.32*n^(29/6:ℝ)*h^7-23*n^(19/4:ℝ)*h^7) * |D| +
  (0.146*n^(47/6:ℝ)*h^(65/6:ℝ) - 0.114*n^(31/4:ℝ)*h^(43/4:ℝ) +
   2.51*n^(35/6:ℝ)*h^10-0.74*n^(23/4:ℝ)*h^10)*|D|^(3/2:ℝ)
def claim_15 : Prop := ∀ (k : ℤ) (n h : ℕ), 5 ≤ k → 0 < n → 0 < h →
  h ∣ Nat.gcd n 24 → IsCoprime ((↑(n/h):ℤ) - 1) (2*(h:ℤ)) →
  let D := (1-8*(k:ℝ))
  ∃ u : ℕ, n = 2*u ∧ 0 < u ∧ h ∣ u ∧ ∃ z, mxLim 1 (mxZTerm k u h) z ∧
    ‖z‖ ≤ (if n=2 then 3872*|D|+213*|D|^(3/2:ℝ) else mxEuler (n*h)*mxT3 D n h) *
      (1+2.13*|D|^(1/8:ℝ)*Real.log |D|)

def claim_16 : Prop := ∀ k u h₁ h₂ : ℤ, h₁ ≤ h₂ → 0 < k →
  ‖∑ h ∈ Finset.Icc h₁ h₂, if Int.gcd h k = 1 then
      mxE ((u:ℝ)*(Int.gcdA h k)/k) else 0‖ <
    (((k:ℝ)+h₂-h₁)/k+2+2*Real.log k)*Real.sqrt k*Real.sqrt (Int.gcd u k)*k.natAbs.divisors.card

def mxFreeParameters68 : Prop := ∀ n h : ℕ, 0 < n → 0 < h → ∀ k : ℤ, 0 < k →
  ∃ C : ℝ, 0 < C ∧ ∃ c₀ : ℕ, 0 < c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ‖mxS k n h c‖ ≤ C * Real.sqrt c
def mxUnconditionalInitial : Prop := ∀ n h : ℕ, 0 < n → 0 < h → ∀ k : ℤ, 0 < k →
  let K := mxKR k
  let L := ⌊mxCut n k⌋₊
  let B := Real.sqrt n/(Real.pi*K) * ∑ c ∈ Finset.Icc 2 L,
    1 / Real.sqrt c * Real.exp (Real.pi*K/(2*n*c))
  ‖(↑(1/Real.sqrt K):ℂ) * ∑ c ∈ Finset.Icc 2 L,
    (↑(1/(c:ℝ) * mxBes (Real.pi*K/(2*n*c))) : ℂ) * mxS k n h c‖ ≤ B ∧
    B < 1/Real.sqrt (2*n) * Real.exp (Real.pi*K/(4*n))

def mxFreeParameters70 : Prop := ∀ n h : ℕ, 0 < n → 0 < h → ∀ k : ℤ, 0 < k →
  let L := ⌈mxCut n k⌉₊
  ∃ t u z : ℂ, ∃ a : ℝ, mxLim L (mxTail k n h) t ∧ mxLim L (mxZTerm k n h) u ∧
    mxLim 1 (mxZTerm k n h) z ∧
    Filter.Tendsto (fun N => ∑ c ∈ Finset.Icc L N, (c:ℝ)^(-7/2:ℝ)) Filter.atTop (nhds a) ∧
    ‖(↑(1/Real.sqrt (mxKR k)):ℂ) * t‖ ≤ ‖u‖ + Real.pi^2*(8*(k:ℝ)-1)/(20*(n:ℝ)^(7/2:ℝ))*a ∧
    ‖u‖ + Real.pi^2*(8*(k:ℝ)-1)/(20*(n:ℝ)^(7/2:ℝ))*a ≤
      ‖z‖ + Real.pi*mxKR k/(n:ℝ)^(5/2:ℝ) + 7*Real.pi^2*(8*(k:ℝ)-1)/(80*(n:ℝ)^(7/2:ℝ))
def mxFreeParameters71 : Prop := ∀ n h : ℕ, 0 < n → 0 < h → ∀ k : ℤ, 0 < k →
  (∃ z, mxLim 1 (mxZTerm k n h) z) ∧
  ¬ ∃ a : ℝ, Filter.Tendsto (fun N => ∑ c ∈ Finset.Icc 1 N, ‖mxZTerm k n h c‖)
    Filter.atTop (nhds a)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1600000 in
theorem mxSix : mxS 3 3 1 2 = (Real.sqrt 3 : ℂ) := by
  have h2 : mxE (-2) = 1 := by simpa using mxE_int (-2)
  have h10 : mxE (-10) = 1 := by simpa using mxE_int (-10)
  have h12 : mxE (1/2) = -1 := by
    unfold mxE
    push_cast
    convert Complex.exp_pi_mul_I using 2
    ring
  have h52 : mxE (5/2) = -1 := by
    have h := mxEadd 2 (1/2)
    have h' : mxE 2 = 1 := by simpa using mxE_int 2
    rw [h',one_mul,h12,show (2:ℝ)+1/2 = 5/2 by norm_num] at h
    exact h.symm
  norm_num [mxS,mxW,mxSaw,h2,h10,h12,h52,Nat.Coprime, Finset.sum_range_succ]
  rw [← Complex.exp_nat_mul _ 3, ← Complex.exp_nat_mul _ 3, ← Complex.exp_neg, ← Complex.exp_neg]
  push_cast
  have hu : -(Complex.exp (-(((Real.pi:ℂ) - Real.pi/6) * Complex.I))) -
              Complex.exp (((Real.pi:ℂ) - Real.pi/6) * Complex.I) = (Real.sqrt 3 : ℂ) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.cos_pi_sub, show ((Real.pi:ℂ)/6) = ((Real.pi/6 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_six]
    push_cast
    ring
  convert hu using 1
  ring_nf


theorem mxLowerX {x : ℝ} (hx : 1 < x) :
    Real.exp x < Real.sqrt 12 * Real.sinh x := by
  have h : 3 * Real.exp (-x) < Real.exp x := by
    rw [← lt_div_iff₀ (Real.exp_pos (-x)),←Real.exp_sub]
    linarith [Real.add_one_le_exp (x- -x)]
  have ht : 3 < Real.sqrt 12 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12), Real.sqrt_nonneg 12]
  apply lt_trans _ (mul_lt_mul_of_pos_right ht (Real.sinh_pos_iff.mpr (by linarith : 0 < x)))
  rw [Real.sinh_eq]
  linarith

theorem mxK3 : 1 < Real.pi * mxKR 3 / 12 := by
  unfold mxKR
  norm_num
  have hw : 4 < Real.sqrt 23 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 23),Real.sqrt_nonneg 23]
  nlinarith [Real.pi_gt_three]

theorem mxL3 : ⌊mxCut 3 3⌋₊ = 2 := by
  apply (Nat.floor_eq_iff' (by decide : (2:ℕ) ≠ 0)).mpr
  have hw : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 9/4 := by
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
  norm_num [mxCut]
  constructor
  · nlinarith [Real.pi_gt_three, hw.1]
  · nlinarith [Real.pi_lt_four,hw.2, Real.pi_pos]

theorem mxBesselConst (K : ℝ) (hk : 0 < K) :
    Real.sqrt (2/(Real.pi*(Real.pi*K/12))) =
    2 * Real.sqrt 12 / (Real.sqrt 2 * Real.pi * Real.sqrt K) := by
  have hs : 2/(Real.pi*(Real.pi*K/12)) = (2:ℝ)^2*12 / (2*Real.pi^2*K) := by field_simp
  rw [hs,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
    Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq Real.pi_pos.le]

set_option maxHeartbeats 900000 in
theorem mxUnconditionalInitialEvidence : ¬ mxUnconditionalInitial := by
  intro h
  have hu := (h 3 1 (by decide) (by decide) 3 (by decide)).1
  rw [mxL3,Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton,mxSix] at hu
  have hk : 0 < mxKR 3 := by norm_num [mxKR]
  have hx := mxLowerX mxK3
  have hv : 0 < Real.sinh (Real.pi*mxKR 3/12) :=
    Real.sinh_pos_iff.mpr (by linarith [mxK3])
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs] at hu
  norm_num [mxBes] at hu
  rw [← Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2), mxBesselConst _ hk, abs_of_pos (by positivity), abs_of_pos (by positivity),
      abs_of_pos hv, abs_of_pos (by positivity)] at hu
  field_simp at hu
  rw [Real.sq_sqrt hk.le] at hu
  linarith [mul_lt_mul_of_pos_left hx hk]


noncomputable def mxEta (z : ℂ) : ℂ :=
  Complex.exp (2*Real.pi*Complex.I*z/24) *
    ∏' n : ℕ, (1-Complex.exp (2*Real.pi*Complex.I*z*(n+1)))
noncomputable def mxJac (d c : ℤ) : ℤ :=
  (if c < 0 ∧ d < 0 then -1 else 1) *
  ∏ p ∈ c.natAbs.primeFactors,
    (if (p:ℤ) ∣ d then (0:ℤ) else if (Finset.range p).filter
      (fun (r : ℕ) => (p:ℤ) ∣ (r:ℤ)^2-d) = ∅ then -1 else 1) ^ (c.natAbs.factorization p)
noncomputable def mxRad (d d' : ℤ) (c : ℕ) : ℂ :=
  let v := 1/24*((c:ℝ)-1/c)*(2*(d:ℝ)+d'-(d:ℝ)^2*d')
  if c % 2 = 1 then
    (mxJac (-d) c : ℂ) * mxE (-1/8*((c:ℝ)-1) - v)
  else (mxJac (-(c:ℤ)) d : ℂ) * mxE (-1/8*(2-(c:ℝ)*d-d) - v)
def claim_63 : Prop :=
  (∀ (a b d : ℤ) (c : ℕ), 0 < c → a*d-b*c = 1 → ∀ z : ℂ, 0 < z.im →
    mxEta ((a*z+b)/(c*z+d)) =
      (1-Complex.I)/Real.sqrt 2 * mxW (-d) c * mxE (((a:ℝ)+d)/(24*c)) *
      ((c*z+d)^(1/2:ℂ)) * mxEta z) ∧
  (∀ (d d' : ℤ) (c : ℕ), 0 < c → (c:ℤ) ∣ d*d'-1 →
    mxW d c = mxRad d d' c)
noncomputable def mxDivConst (e : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range ⌈(2:ℝ)^(1/e)⌉₊).filter Nat.Prime,
    1/(e*Real.log p*Real.exp (1-e*Real.log p))
def claim_86 : Prop :=
  (∀ e : ℝ, 0 < e → ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ mxDivConst e * (n:ℝ)^e) ∧
  (∀ (e : ℝ) (p : ℕ), 0 < e → Nat.Prime p →
   ((p:ℝ) < 2^(1/e) ↔ ∃ a : ℕ, 1 < ((a:ℝ)+1)/(p:ℝ)^(e*a))) ∧
  (9.11 ≤ mxDivConst (1/4) ∧ mxDivConst (1/4) < 9.12) ∧
  (∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ 8.55 * (n:ℝ)^(1/4:ℝ))


structure MxM where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq
structure MxT where
  f : ℤ
  g : ℤ
  l : ℤ
  x : ℤ
  y : ℤ
  deriving DecidableEq

def mxId : MxM := ⟨1,0,0,1⟩
def mxOpp (A : MxM) : MxM := ⟨-A.a,-A.b,-A.c,-A.d⟩
def mxInv (A : MxM) : MxM := ⟨A.d,-A.b,-A.c,A.a⟩
def mxComp (A B : MxM) : MxM :=
  ⟨A.a*B.a+A.b*B.c, A.a*B.b+A.b*B.d, A.c*B.a+A.d*B.c, A.c*B.b+A.d*B.d⟩
def mxPow (A : MxM) : ℕ → MxM
  | 0 => mxId
  | n+1 => mxComp (mxPow A n) A
def mxSL (A : MxM) : Prop := A.a*A.d-A.b*A.c = 1
def mxGamma (n : ℤ) (A : MxM) : Prop := mxSL A ∧ n ∣ A.c
def mxTwist (n h : ℤ) (A : MxM) : Prop :=
  mxGamma (n/h) A ∧ h ∣ A.a * (A.c / (n/h)) - A.b * A.d
def mxAct (t : MxT) (A : MxM) : MxT :=
  ⟨t.f*A.a^2+t.g*A.a*A.c+t.l*A.c^2,
   2*t.f*A.a*A.b+t.g*(A.a*A.d+A.b*A.c)+2*t.l*A.c*A.d,
   t.f*A.b^2+t.g*A.b*A.d+t.l*A.d^2, A.d*t.x-A.b*t.y, -A.c*t.x+A.a*t.y⟩
def mxDisc (t : MxT) : ℤ := t.g^2 - 4*t.f*t.l
def mxVal (t : MxT) : ℤ := t.f*t.x^2 + t.g*t.x*t.y + t.l*t.y^2
def mxOrd (n C D : ℤ) : Set MxT := {t | 0 < t.f ∧ 0 < t.l ∧ mxDisc t = D ∧
  n ∣ t.f ∧ n ∣ t.y ∧ IsCoprime t.x t.y ∧ mxVal t = n*C}
def mxQhyp (n h : ℤ) : Prop :=
  0 < n ∧ 0 < h ∧ h ∣ n ∧ h ∣ (24:ℤ) ∧ IsCoprime (n/h-1) h
def mxMarked (n h C D : ℤ) : Set MxT := {t | 0 < t.f ∧ 0 < t.l ∧ mxDisc t = D ∧
  n/h ∣ t.f ∧ n/h ∣ t.y ∧ IsCoprime t.x t.y ∧ h ∣ t.l - t.f/(n/h) ∧ h * mxVal t = C}
def mxOrbits (Γ : MxM → Prop) (U : Set MxT) : Set (Set MxT) :=
  {v | ∃ t ∈ U, v = {u | ∃ A, Γ A ∧ mxAct t A = u}}
def mxRoots (N r : ℤ) : Set ℤ := {m | 0 ≤ m ∧ m < 2*N ∧ 4*N ∣ m^2-r}

def claim_14 : Prop :=
  (∀ n C D : ℤ, 0 < n → 0 < C → D < 0 →
    Nonempty (↥(mxRoots (n*C) D) ≃ ↥(mxOrbits (mxGamma n) (mxOrd n C D)))) ∧
  (∀ n h C D : ℤ, mxQhyp n h → 0 < C → D < 0 →
    Nonempty (↥(mxRoots (n*C) (D + 4*C^2*(n/h))) ≃ ↥(mxOrbits (mxTwist n h) (mxMarked n h C D))))
theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  obtain ⟨e⟩ := h.2 2 1 1 (-7) (by norm_num [mxQhyp]; exact ⟨1,0,by norm_num⟩) (by decide) (by decide)
  have ht := (e ⟨1,by norm_num [mxRoots]⟩).property
  obtain ⟨t,ht',_⟩ := ht
  obtain ⟨_,_,_,hf,hy,_,_,hv⟩ := ht'
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hw⟩ := hy
  norm_num [mxVal,hu,hw] at hv
  have hz : 2 ∣ (1:ℤ) := ⟨u*t.x^2 + t.g*t.x*v + 2*t.l*v^2, by linear_combination -hv⟩
  exact (by decide : ¬ (2 ∣ (1:ℤ))) hz

def claim_73 : Prop := ∀ C D : ℤ, 0 < C → D < 0 → ∀ t ∈ mxOrd 1 C D,
  ∀ A : MxM, mxSL A → mxDisc (mxAct t A) = mxDisc t ∧ mxVal (mxAct t A) = mxVal t

set_option maxHeartbeats 1000000 in
theorem mxActs (t : MxT) (A : MxM) (ha : mxSL A) :
  mxDisc (mxAct t A) = mxDisc t ∧ mxVal (mxAct t A) = mxVal t := by
  unfold mxSL at ha
  constructor
  · calc
      _ = mxDisc t * (A.a*A.d-A.b*A.c)^2 := by unfold mxDisc mxAct; dsimp; ring
      _ = _ := by rw [ha]; ring
  · calc
      _ = mxVal t * (A.a*A.d-A.b*A.c)^2 := by unfold mxVal mxAct; dsimp; ring
      _ = _ := by rw [ha]; ring

theorem prove_claim_73 : claim_73 := by
  intro _ _ _ _ t _ A h
  exact mxActs t A h

def claim_74 : Prop := ∀ C D : ℤ, 0 < C → D < 0 →
  Nonempty (↥(mxRoots C 1) ≃ ↥(mxOrbits mxSL (mxOrd 1 C D)))

theorem refute_claim_74 : ¬ claim_74 := by
  intro h
  obtain ⟨e⟩ := h 2 (-3) (by decide) (by decide)
  obtain ⟨t,ht,_⟩ := (e ⟨1,by norm_num [mxRoots]⟩).property
  obtain ⟨_,_,hd,_,_,hxy,hv⟩ := ht
  obtain ⟨u,v,hc⟩ := hxy
  let A : MxM := ⟨t.x,-v,t.y,u⟩
  have ha : mxSL A := by unfold mxSL A; dsimp; linear_combination hc
  have hD := (mxActs t A ha).1.trans hd
  have hF : (mxAct t A).f = 2 := by simpa [mxAct, A, mxVal] using hv
  rw [mxDisc,hF] at hD
  have hh : (mxAct t A).g^2 % 8 = 5 := by omega
  have hh' : ((mxAct t A).g % 8)^2 % 8 = 5 := by
    rw [sq,← Int.mul_emod,←sq]
    exact hh
  have hh'' : (mxAct t A).g % 8 < 8 := by omega
  have hh''' : 0 ≤ (mxAct t A).g % 8 := by omega
  interval_cases (mxAct t A).g % 8 <;> norm_num at hh'

def claim_75 : Prop := ∀ n C D : ℤ, 0 < n → 0 < C → D < 0 → mxOrd 1 C D = mxOrd n C D
theorem refute_claim_75 : ¬ claim_75 := by
  intro h
  have ht : (⟨1,0,1,1,0⟩ : MxT) ∈ mxOrd 1 1 (-4) := by norm_num [mxOrd,mxVal,mxDisc]; exact ⟨1,0,by norm_num⟩
  rw [h 2 1 (-4) (by decide) (by decide) (by decide)] at ht
  norm_num [mxOrd,mxVal] at ht

def claim_77 : Prop := ∀ n C D : ℤ, 0 < n → 0 < C → D < 0 → mxMarked n 1 C D = mxOrd n C D
theorem refute_claim_77 : ¬ claim_77 := by
  intro h
  have ht : (⟨2,1,1,1,0⟩ : MxT) ∈ mxOrd 2 1 (-7) := by norm_num [mxOrd,mxVal,mxDisc]; exact ⟨1,0,by norm_num⟩
  rw [← h 2 1 (-7) (by decide) (by decide) (by decide)] at ht
  norm_num [mxMarked,mxVal] at ht

def claim_80 : Prop := ∀ n h : ℤ, mxQhyp n h → ∀ A, mxGamma (n/h) A →
  (h ∣ A.a * (A.c / (n/h)) - A.b * A.d ↔
    ∃ l : ℤ, IsCoprime l h ∧ h ∣ A.a - l*A.d ∧ h ∣ A.b - l)
theorem refute_claim_80 : ¬ claim_80 := by
  intro h
  obtain ⟨l,hl,_,h0⟩ := (h 4 2 (by norm_num [mxQhyp]; exact ⟨1,0,by norm_num⟩) mxId
    (by norm_num [mxGamma, mxSL, mxId])).mp (by norm_num [mxId])
  norm_num [mxId] at h0
  obtain ⟨u,v,hv⟩ := hl
  obtain ⟨k,hk⟩ := h0
  rw [hk] at hv
  have hz : 2 ∣ (1:ℤ) := ⟨u*k+v,by linear_combination -hv⟩
  exact (by decide : ¬ (2 ∣ (1:ℤ))) hz


def claim_79 : Prop := ∀ d l : ℤ, d ∣ 24 → IsCoprime l d → d ∣ l^2-1

theorem prove_claim_79 : claim_79 := by
  intro d l hd h
  apply (show IsCoprime (l^3) d from h.pow_left).symm.dvd_of_dvd_mul_left
  apply hd.trans
  have he := Int.mod_modEq l 24
  have he' := (he.pow 3).mul ((he.pow 2).sub (Int.ModEq.refl 1))
  have he'' : (l%24)^3*((l%24)^2-1) ≡ 0 [ZMOD 24] := by
    have hm : 0 ≤ l%24 := by omega
    have hm' : l%24 < 24 := by omega
    interval_cases l%24 <;> decide
  simpa using (he''.symm.trans he').dvd

def mxGroup (Γ : MxM → Prop) : Prop :=
  Γ mxId ∧ (∀ A, Γ A → Γ (mxInv A)) ∧ (∀ A B, Γ A → Γ B → Γ (mxComp A B))
def mxAction (Γ : MxM → Prop) (U : Set MxT) : Prop :=
  (∀ t ∈ U, mxAct t mxId = t) ∧
  (∀ t ∈ U, ∀ A, Γ A → mxAct t A ∈ U) ∧
  (∀ t ∈ U, ∀ A B, Γ A → Γ B → mxAct (mxAct t A) B = mxAct t (mxComp A B))
def claim_76 : Prop := ∀ n C D : ℤ, 0 < n → 0 < C → D < 0 →
  mxAction (mxGamma n) (mxOrd n C D)

theorem mxPos (t : MxT) (hf : 0 < t.f) (hd : mxDisc t < 0)
    (u v : ℤ) (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < t.f*u^2+t.g*u*v+t.l*v^2 := by
  by_cases hv : v = 0
  · norm_num [hv]
    exact mul_pos hf (sq_pos_of_ne_zero (huv.resolve_right (not_not.mpr hv)))
  have h : 0 < (2*t.f*u+t.g*v)^2 + -mxDisc t * v^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (neg_pos.mpr hd) (sq_pos_of_ne_zero hv))
  have H : 0 < 4*t.f*(t.f*u^2+t.g*u*v+t.l*v^2) := by
    convert h using 1
    unfold mxDisc
    ring
  exact pos_of_mul_pos_right H (by linarith)

set_option maxHeartbeats 1500000 in
theorem prove_claim_76 : claim_76 := by
  intro n C D hn hc hd
  refine ⟨fun t _ => ?_,?_,?_⟩
  · simp [mxAct,mxId]
  · intro t ht A ha
    obtain ⟨hf,_,hD,hnf,hny,hxy,hval⟩ := ht
    obtain ⟨ha,hcA⟩ := ha
    obtain ⟨hh,hv⟩ := mxActs t A ha
    have hup : A.a ≠ 0 ∨ A.c ≠ 0 := by
      by_contra! hs
      simp [mxSL,hs.1,hs.2] at ha
    have hvp : A.b ≠ 0 ∨ A.d ≠ 0 := by
      by_contra! hs
      simp [mxSL,hs.1,hs.2] at ha
    refine ⟨mxPos t hf (hD ▸ hd) _ _ hup, mxPos t hf (hD ▸ hd) _ _ hvp, hh.trans hD,?_,?_,?_,hv.trans hval⟩
    · exact dvd_add (dvd_add (dvd_mul_of_dvd_left hnf _) (dvd_mul_of_dvd_right hcA _))
        (dvd_mul_of_dvd_right (dvd_pow hcA (by decide)) _)
    · exact dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr hcA) _) (dvd_mul_of_dvd_right hny _)
    · obtain ⟨u,v,huv⟩ := hxy
      refine ⟨A.a*u+A.c*v,A.b*u+A.d*v,?_⟩
      unfold mxSL at ha
      change _ * (A.d*t.x-A.b*t.y) + _ * (-A.c*t.x+A.a*t.y) = 1
      linear_combination (u*t.x+v*t.y)*ha + huv
  · intro t _ A B _ _
    unfold mxComp mxAct
    dsimp
    congr 1 <;> ring

def claim_78 : Prop := ∀ n h C D : ℤ, mxQhyp n h → 0 < C → D < 0 →
  mxGroup (mxTwist n h) ∧ mxAction (mxTwist n h) (mxMarked n h C D)

def mxFix (A : MxM) (t : MxT) : Prop :=
  (mxAct t A).f = t.f ∧ (mxAct t A).g = t.g ∧ (mxAct t A).l = t.l
def mxFin (A : MxM) : Prop := ∃ k : ℕ, 0 < k ∧ mxPow A k = mxId
def mxOrder (A : MxM) (k : ℕ) : Prop :=
  0 < k ∧ mxPow A k = mxId ∧ ∀ j, 0 < j → j < k → mxPow A j ≠ mxId

def mxOvergroup (n h : ℤ) (M : ℚ × ℚ × ℚ × ℚ) : Prop :=
  ∃ a b c d : ℤ, a*d - b*(n/h)*c = 1 ∧ M = ((a:ℚ),(b:ℚ)/h,(n:ℚ)*c,(d:ℚ))
def mxSemicolonGroup (n h : ℤ) (M : ℚ × ℚ × ℚ × ℚ) : Prop :=
  ∃ a b c d : ℤ, a*d - b*(n/h)*c = 1 ∧ M = ((a:ℚ),(b:ℚ)/h,(n:ℚ)*c,(d:ℚ)) ∧
    h ∣ a*c - b*d
def mxConjugated (h : ℤ) (A : MxM) : ℚ × ℚ × ℚ × ℚ :=
  ((A.a:ℚ),(A.b:ℚ)/h,(h:ℚ)*A.c,(A.d:ℚ))
def claim_82 : Prop := ∀ n h : ℤ, mxQhyp n h →
  (∀ M, mxSemicolonGroup n h M → mxOvergroup n h M) ∧
  (∀ M, mxOvergroup n h M ↔ ∃ A, mxGamma (n/h) A ∧ M = mxConjugated h A) ∧
  ∀ A, mxGamma (n/h) A →
    ((∀ t, 0 < t.f → mxDisc t < 0 → mxFix A t → mxFin A) ∧
     (mxFin A → mxOrder A 2 ∨ mxOrder A 4 ∨ mxOrder A 6))


theorem refute_claim_82 : ¬ claim_82 := by
  intro hh
  have hh' := ((hh 2 1 (by norm_num [mxQhyp];exact ⟨1,0,by norm_num⟩)).2.2 mxId (by norm_num [mxGamma, mxSL,mxId])).2 ⟨1, by decide, rfl⟩
  rcases hh' with h|h|h <;> exact h.2.2 1 (by decide) (by decide) rfl


theorem mxSquareMod8 (u : ℤ) : u^2 % 8 = 0 ∨ u^2 % 8 = 1 ∨ u^2 % 8 = 4 := by
  have hu : (u%8)^2 % 8 = u^2 % 8 := (Int.mod_modEq u 8).pow 2
  rw [← hu]
  have hm : 0 ≤ u%8 := by omega
  have hm' : u%8 < 8 := by omega
  interval_cases u%8 <;> decide

theorem mxDescent (D m : ℤ) (hd : D % 8 = 1) (hm : m = 1 ∨ m = 3) :
    ∀ c b : ℤ, c ≠ 0 → D * c^2 = -m*b^2 → False := by
  intro c
  induction c using WellFounded.induction (measure (fun z : ℤ => z.natAbs)).wf with
  | h c ih =>
    intro b hc he
    have hh := congrArg (fun x : ℤ => x % 8) he
    rw [Int.mul_emod D, Int.mul_emod (-m), hd] at hh
    have hh' : c^2 % 8 ≠ 1 ∧ b^2 % 8 ≠ 1 := by
      rcases hm with rfl|rfl <;>
        rcases mxSquareMod8 c with h|h|h <;>
        rcases mxSquareMod8 b with g|g|g <;> (first | (norm_num [h,g] at hh; done) | norm_num [h,g])
    have ev (x : ℤ) (h : x^2 % 8 ≠ 1) : ∃ u, x = 2*u := by
      have h8 : (x%8)^2 % 8 = x^2 % 8 := (Int.mod_modEq x 8).pow 2
      have hu : x%8 = 0 ∨ x%8 = 2 ∨ x%8 = 4 ∨ x%8 = 6 := by
        rw [←h8] at h
        have hlo : 0 ≤ x%8 := by omega
        have hhi : x%8 < 8 := by omega
        interval_cases x%8 <;> (first | (norm_num at h; done) | norm_num)
      exact ⟨x/2,by omega⟩
    obtain ⟨u,hu⟩ := ev c hh'.1
    obtain ⟨v,hv⟩ := ev b hh'.2
    apply ih u (by change u.natAbs < c.natAbs; omega) v (by omega)
    rw [hu,hv] at he
    have hz : 4*(D*u^2 + m*v^2) = 0 := by linear_combination he
    nlinarith

set_option maxHeartbeats 1500000 in
theorem mxStab (t : MxT) (A : MxM) (hs : mxSL A) (hf : 0 < t.f)
    (hD : mxDisc t < 0) (hd : mxDisc t % 8 = 1) (h : mxFix A t) :
    A = mxId ∨ A = mxOpp mxId := by
  obtain ⟨h1,h2,h3⟩ := h
  unfold mxAct at h1 h2 h3
  dsimp at h1 h2 h3
  unfold mxSL at hs
  have ha : t.f * (A.a - A.d) = -t.g*A.c := by
    suffices hz : 2*(t.f*(A.a-A.d)+t.g*A.c) = 0 by linarith
    linear_combination 2*A.d*h1 - A.c*h2 - (2*t.f*A.a + t.g*A.c)*hs
  have hb : t.f * A.b = -t.l*A.c := by
    suffices hz : 2*(t.f*A.b+t.l*A.c) = 0 by linarith
    linear_combination A.d*h2 - 2*A.c*h3 - (2*t.f*A.b + t.g*A.d)*hs
  have ht : t.f^2*((A.a + A.d)^2-4) = mxDisc t * A.c^2 := by
    unfold mxDisc
    linear_combination (t.f * (A.a-A.d) - t.g*A.c) * ha + 4*t.f*A.c*hb + 4*t.f^2*hs
  by_cases hc : A.c = 0
  · have he : A.a = A.d := by
      rw [hc,mul_zero] at ha
      exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hf.ne')
    have he' : A.b = 0 := by
      rw [hc,mul_zero] at hb
      exact (mul_eq_zero.mp hb).resolve_left hf.ne'
    have hw : A.d = 1 ∨ A.d = -1 := by
      rw [he,hc] at hs
      exact (sq_eq_one_iff.mp (by nlinarith))
    rcases hw with hw|hw <;> cases A <;> simp_all [mxId,mxOpp]
  · have hl : (A.a+A.d)^2 < 4 := by
      have hr := mul_neg_of_neg_of_pos hD (sq_pos_of_ne_zero hc)
      rw [← ht] at hr
      exact sub_neg.mp (neg_of_mul_neg_right hr (sq_nonneg _))
    have hw : A.a + A.d = 0 ∨ (A.a+A.d)^2 = 1 := by
      have hu : A.a+A.d < 2 := by nlinarith
      have hv : -2 < A.a+A.d := by nlinarith
      interval_cases A.a + A.d <;> decide
    exfalso
    rcases hw with hw|hw
    · rw [hw] at ht
      apply mxDescent (mxDisc t) 1 hd (Or.inl rfl) A.c (2*t.f) hc
      linear_combination -ht
    · rw [hw] at ht
      apply mxDescent (mxDisc t) 3 hd (Or.inr rfl) A.c t.f hc
      linear_combination -ht

def claim_83 : Prop := ∀ n h : ℤ, mxQhyp n h → ∀ t : MxT,
  0 < t.f → 0 < t.l → mxDisc t < 0 → mxDisc t % 8 = 1 →
  n/h ∣ t.f → h ∣ t.l - t.f/(n/h) → ∀ A,
  mxTwist n h A ∧ mxFix A t ↔ A = mxId ∨ A = mxOpp mxId
theorem prove_claim_83 : claim_83 := by
  intro n h _ t hf _ hd hm _ _ A
  constructor
  · rintro ⟨hg,hf'⟩
    exact mxStab t A hg.1.1 hf hd hm hf'
  · rintro (rfl|rfl) <;> norm_num [mxTwist,mxGamma,mxSL,mxId,mxOpp,mxFix,mxAct]

def claim_81 : Prop := ∀ n k C : ℤ, mxQhyp n k → 0 < C →
  ∀ t ∈ mxMarked n k C (1-8*k), ∀ u ∈ mxMarked n k C (1-8*k), t.f = u.f → t.g = u.g → t.l = u.l →
    ∃ A, mxTwist n k A ∧ mxAct t A = u ∧ mxFin A
theorem refute_claim_81 : ¬ claim_81 := by
  intro h
  let t : MxT := ⟨2,3,7,1,4⟩
  let u : MxT := ⟨2,3,7,7,-4⟩
  have ht : t ∈ mxMarked 12 6 756 (1-8*6) := by
    norm_num [t,mxMarked,mxDisc,mxVal]
    exact ⟨1,0,by norm_num⟩
  have hu : u ∈ mxMarked 12 6 756 (1-8*6) := by
    norm_num [u,mxMarked,mxDisc,mxVal]
    exact ⟨-1,-2,by norm_num⟩
  obtain ⟨A,hA,hf,_⟩ := h 12 6 756 (by norm_num [mxQhyp];exact ⟨1,0,by norm_num⟩)
    (by decide) t ht u hu rfl rfl rfl
  have hfix : mxFix A t := by rw [mxFix,hf]; exact ⟨rfl,rfl,rfl⟩
  rcases mxStab t A hA.1.1 (by decide) (by decide) (by decide) hfix with rfl|rfl <;>
    norm_num [mxAct,t,u,mxId,mxOpp] at hf


def mxRange (n h D α β γ : ℤ) : Prop :=
  let d := |(D:ℝ)|
  let b := (n:ℝ)^2*h^2/(16*n) * (3*Real.sqrt (d/3) + 44*h*d/39)
  let c := (d+(β:ℝ)^2)/(4*(↑(n/h):ℝ)*α)
  0 < α ∧ (α:ℝ) ≤ b ∧ b < (1/12:ℝ)*n*h^3*d ∧
  |(β:ℝ)| < (n:ℝ)^2*h^3*d/12 ∧ 0 < γ ∧ (γ:ℝ) ≤ c ∧
  c < (if n=2 then d/7 else (n:ℝ)^2*h^4*d/44)
def mxIsForm (n h D : ℤ) (t : MxT) : Prop :=
  0 < t.f ∧ 0 < t.l ∧ mxDisc t = D ∧ n/h ∣ t.f ∧ h ∣ t.l - t.f/(n/h)
def mxConjLower (n h : ℤ) (A : MxM) : Prop := mxGamma n A ∧ h ∣ A.b
def mxBounds (n h D : ℤ) (t : MxT) : Prop :=
  ∃ A, mxConjLower n h A ∧ mxTwist n h A ∧
  ∃ α β γ, (mxAct t A).f = (n/h)*α ∧ (mxAct t A).g = β ∧ (mxAct t A).l = γ ∧
    mxRange n h D α β γ ∧ h ∣ γ - α ∧ |β| ≤ n*α
def mxReduce (h D : ℤ) (t : MxT) : Prop :=
  (∃ A, mxSL A ∧ |(mxAct t A).g| ≤ (mxAct t A).f ∧ (mxAct t A).f ≤ (mxAct t A).l ∧
    ((mxAct t A).f:ℝ)/h ≤ Real.sqrt (|(D:ℝ)|/3) ∧
    ((mxAct t A).l:ℝ)/h ≤ 11*h*|(D:ℝ)|/39)
def claim_85 : Prop := ∀ n h D : ℤ, mxQhyp n h → 2*h ≤ n → 2 ∣ n → D ≤ -39 →
  ((∀ t, 0 < t.f → 0 < t.l → mxDisc t = D*h^2 → mxReduce h D t) ∧
   (∀ t, mxIsForm n h D t → mxBounds n h D t))
theorem refute_claim_85 : ¬ claim_85 := by
  intro h
  obtain ⟨_,_,_,_,_,_,_,_,_,hu⟩ :=
    (h 2 1 (-39) (by norm_num [mxQhyp];exact ⟨1,0,by norm_num⟩) (by decide)
      (by decide) (by decide)).2 ⟨2,1,5,1,0⟩ (by norm_num [mxIsForm,mxDisc])
  have hb := hu.1.2.2.1
  norm_num at hb
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13), Real.sqrt_nonneg 13]


def mxCoset (H : MxM → Prop) (M : MxM) : Set MxM :=
  {X | ∃ A, H A ∧ mxComp A M = X}
def mxQuot (H G : MxM → Prop) : Set (Set MxM) :=
  {v | ∃ M, G M ∧ mxCoset H M = v}
def mxPairs (N : ℤ) : Set (ℤ × ℤ) :=
  {p | 0 < p.1 ∧ p.1 ∣ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N/p.1 ∧
    Int.gcd (Int.gcd p.2 p.1) (N / p.1) = 1}
def mxCD (N : ℤ) (p : ℤ × ℤ) (A : MxM) : Prop :=
  mxSL A ∧ A.c = p.1 ∧ IsCoprime A.d p.1 ∧ N/p.1 ∣ A.d - p.2
def claim_84 : Prop :=
  (∀ n h : ℤ, mxQhyp n h → ∀ A, mxConjLower n h A → mxTwist n h A) ∧
  (∀ N : ℤ, 0 < N →
    (Nat.card ↥(mxQuot (mxGamma N) mxSL) : ℝ) = (N:ℝ)*mxEuler N.toNat ∧
    ∃ E : ↥(mxPairs N) ≃ ↥(mxQuot (mxGamma N) mxSL), ∀ p,
      (∀ A, mxCD N p.val A → mxCoset (mxGamma N) A = (E p).val) ∧
      (∃ A, mxCD N p.val A) ∧
      (p.val.1 = N → (E p).val = mxCoset (mxGamma N) mxId) ∧
      (∃ A, mxSL A ∧ mxCoset (mxGamma N) A = (E p).val ∧
        A.c = (if p.val.1 = N then 0 else p.val.1) ∧ 2*A.c ≤ N ∧
        (A.c ≠ 0 → 2*|A.a| ≤ A.c) ∧ (4 ≤ N ∨ A.c ≠ 0 → 4*|A.a| ≤ N)))

def mxClasses (Γ : MxM → Prop) (P : MxT → Prop) : Set (Set MxT) :=
  mxOrbits Γ {t | t.x = 0 ∧ t.y = 0 ∧ P t}
noncomputable def mxClNo (D : ℤ) (prim : Bool) : ℝ :=
  Nat.card ↥(mxClasses mxSL (fun t => 0 < t.f ∧ mxDisc t = D ∧
    (prim = true → Int.gcd (Int.gcd t.f t.g) t.l = 1)))
noncomputable def mxClassBound (D : ℤ) : ℝ :=
  0.32*Real.sqrt |(D:ℝ)| + 0.681*|(D:ℝ)|^(5/8:ℝ)*Real.log |(D:ℝ)|
def claim_88 : Prop := ∀ n h k : ℤ, mxQhyp n h → IsCoprime (n/h-1) (2*h) → 5 ≤ k →
  let D := 1-8*k
  let r := |(D:ℝ)|
  let C := (Nat.card ↥(mxClasses (mxTwist n h) (mxIsForm n h D)) : ℝ)
  let C₀ := (Nat.card ↥(mxClasses (mxGamma (n/h)) (fun t => 0 < t.f ∧ mxDisc t = D ∧ n/h ∣ t.f)) : ℝ)
  let I := (Nat.card ↥(mxQuot (mxTwist n h) (mxGamma (n/h))) : ℝ)
  let J := (Nat.card ↥(mxQuot (mxConjLower n h) mxSL) : ℝ)
  let S := D.natAbs.divisors.filter (fun m => m^2 ∣ D.natAbs)
  let U := Real.sqrt r/(2*Real.pi)*(∑ m ∈ S, (2-Real.log m)/m) +
    Real.sqrt r * Real.log r/(4*Real.pi)*(∑ _m ∈ S, (1:ℝ))
  C = C₀*I ∧ C ≤ mxClNo D false * J ∧ mxGroup (mxConjLower n h) ∧
  J = (Nat.card ↥(mxQuot (mxGamma (n*h)) mxSL) : ℝ) ∧
  mxClNo D true < Real.sqrt r / Real.pi * (2+Real.log r) ∧
  mxClNo D false / 2 = 1/2 * ∑ m ∈ S, mxClNo (D/(m:ℤ)^2) true ∧
  mxClNo D false / 2 < U ∧ U < mxClassBound D ∧
  C/2 < mxClassBound D*n*h*mxEuler (n*h).toNat



/- Independent ATLAS input via GAP CTblLib 1.3.11: ctomathi.tbl M24;
ctomaxi3.tbl M24 -> 2^11:M24 -> Co1, ctoconja.tbl Co1 and 2.Co1.
Class order 1A 2AB 3AB 4ABC 5A 6AB 7AB 8A 10A 11A 12AB 14AB 15AB 21AB 23AB.
Successive slots (a,b) are (a + b sqrt(-D))/2, D=7 on 7,14,21;
15 on 15; 23 on 23; elsewhere b=0. Addition and signed multiplicity
are exactly componentwise. These are character values, not inferred
multiplicities. 673750 in the two Galois positions uses the same orientation
as the pair of 770's. The spin rows are the 24-dimensional permutation
lift, with the odd order lift on 3B and 21AB. Every class is retained.
The first entry of each column pair is twice the character's real part. -/
abbrev mRow := List ℤ
def mLin : List (ℤ × mRow) → mRow
  | [] => List.replicate 52 0
  | (c, v) :: vs => List.zipWith (fun a b => c * a + b) v (mLin vs)

def mam0 : mRow := [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0]
def mam1 : mRow := [46, 0, 14, 0, -2, 0, 10, 0, -2, 0, -2, 0, 6, 0, -2, 0, 6, 0, 2, 0, -2, 0, 4, 0, 4, 0, 2, 0, -2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0]
def mam2 : mRow := [90, 0, -6, 0, 10, 0, 0, 0, 6, 0, -6, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -1, 1, -1, -1, -2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 1, -1, 1, 1, 0, 0, 0, 0, -1, 1, -1, -1, -2, 0, -2, 0]
def mam3 : mRow := [90, 0, -6, 0, 10, 0, 0, 0, 6, 0, -6, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -1, -1, -1, 1, -2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 1, 1, 1, -1, 0, 0, 0, 0, -1, -1, -1, 1, -2, 0, -2, 0]
def mam4 : mRow := [462, 0, 14, 0, -18, 0, -6, 0, 0, 0, -2, 0, -2, 0, 6, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 2, 0, 2, 0]
def mam5 : mRow := [462, 0, 14, 0, -18, 0, -6, 0, 0, 0, -2, 0, -2, 0, 6, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 2, 0, 2, 0]
def mam6 : mRow := [504, 0, 56, 0, 24, 0, 18, 0, 0, 0, 8, 0, 8, 0, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, -2, 0, -2, 0]
def mam7 : mRow := [506, 0, 26, 0, -22, 0, 20, 0, 2, 0, -6, 0, 2, 0, 2, 0, 6, 0, -4, 0, 2, 0, 2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0]
def mam8 : mRow := [966, 0, 70, 0, 6, 0, 12, 0, 0, 0, 6, 0, 6, 0, 6, 0, -4, 0, 4, 0, 0, 0, 0, 0, 0, 0, -2, 0, -4, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mam9 : mRow := [1540, 0, -28, 0, 20, 0, 10, 0, -14, 0, 4, 0, -4, 0, -4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1]
def mam10 : mRow := [1540, 0, -28, 0, 20, 0, 10, 0, -14, 0, 4, 0, -4, 0, -4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1]
def mam11 : mRow := [1980, 0, -36, 0, -20, 0, 0, 0, 6, 0, 12, 0, 4, 0, -4, 0, 0, 0, 0, 0, -2, 0, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 1, -1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 2, 0, 2, 0]
def mam12 : mRow := [1980, 0, -36, 0, -20, 0, 0, 0, 6, 0, 12, 0, 4, 0, -4, 0, 0, 0, 0, 0, -2, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, -1, -1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 2, 0, 2, 0]
def mam13 : mRow := [2070, 0, 54, 0, 70, 0, 0, 0, 12, 0, 6, 0, -2, 0, 6, 0, 0, 0, 0, 0, 4, 0, -2, 0, -2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0]
def mam14 : mRow := [2070, 0, -42, 0, -10, 0, 0, 0, -6, 0, 6, 0, 6, 0, -2, 0, 0, 0, 0, 0, 2, 0, -2, 2, -2, -2, -2, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0]
def mam15 : mRow := [2070, 0, -42, 0, -10, 0, 0, 0, -6, 0, 6, 0, 6, 0, -2, 0, 0, 0, 0, 0, 2, 0, -2, -2, -2, 2, -2, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0]
def mam16 : mRow := [2530, 0, 98, 0, -30, 0, 10, 0, 16, 0, -14, 0, 2, 0, -6, 0, 0, 0, 2, 0, 0, 0, -4, 0, -4, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0]
def mam17 : mRow := [3542, 0, -42, 0, 22, 0, 32, 0, 14, 0, 6, 0, -10, 0, -2, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mam18 : mRow := [4048, 0, 16, 0, 48, 0, -2, 0, 16, 0, 16, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 2, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 2, 0, 2, 0, -2, 0, -2, 0, 2, 0, 2, 0, 0, 0, 0, 0]
def mam19 : mRow := [4554, 0, 42, 0, -38, 0, 0, 0, 12, 0, -6, 0, 2, 0, -6, 0, -6, 0, 0, 0, 4, 0, 4, 0, 4, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0]
def mam20 : mRow := [6624, 0, 96, 0, 32, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, -4, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0]
def mam21 : mRow := [7040, 0, 128, 0, 0, 0, 20, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 2, 0, 2, 0]
def mam22 : mRow := [10626, 0, 98, 0, 18, 0, -30, 0, 0, 0, 2, 0, -6, 0, -6, 0, 6, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mam23 : mRow := [11088, 0, -112, 0, 48, 0, 18, 0, 0, 0, -16, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0]
def mam24 : mRow := [11592, 0, -56, 0, 72, 0, -18, 0, 0, 0, -8, 0, 8, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mam25 : mRow := [20790, 0, -42, 0, -90, 0, 0, 0, 0, 0, 6, 0, -2, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0]
def mas0 : mRow := [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0]
def mas1 : mRow := [552, 0, 40, 0, -24, 0, 30, 0, 0, 0, -8, 0, 8, 0, 0, 0, 12, 0, -2, 0, 0, 0, 6, 0, 6, 0, 0, 0, -4, 0, 2, 0, -2, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mas2 : mRow := [598, 0, 86, 0, 22, 0, 40, 0, -2, 0, 6, 0, 22, 0, -2, 0, 18, 0, 8, 0, -2, 0, 10, 0, 10, 0, 6, 0, 2, 0, 4, 0, 0, 0, -2, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0]
def mas3 : mRow := [3542, 0, -42, 0, 22, 0, 32, 0, 14, 0, 6, 0, -10, 0, -2, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mas4 : mRow := [17710, 0, -210, 0, 110, 0, 70, 0, -14, 0, -2, 0, -18, 0, -10, 0, 0, 0, 6, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mas5 : mRow := [34500, 0, 1220, 0, 132, 0, 282, 0, 0, 0, 20, 0, 100, 0, 12, 0, 50, 0, 26, 0, 0, 0, 18, 0, 18, 0, 12, 0, 2, 0, 4, 0, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mas6 : mRow := [54600, 0, 840, 0, 264, 0, 96, 0, 0, 0, 24, 0, 40, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, -4, 0, 0, 0, 0, 0, -2, 0, -2, 0]
def mas7 : mRow := [75348, 0, 84, 0, -108, 0, 180, 0, 0, 0, 4, 0, -12, 0, 12, 0, 18, 0, -12, 0, 0, 0, 0, 0, 0, 0, -4, 0, 2, 0, -2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mas8 : mRow := [88550, 0, 1510, 0, -154, 0, 350, 0, 2, 0, -26, 0, 70, 0, -10, 0, 60, 0, -2, 0, 2, 0, 14, 0, 14, 0, -2, 0, -4, 0, 0, 0, -2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0]
def mas9 : mRow := [161460, 0, 3252, 0, 372, 0, 432, 0, 0, 0, 68, 0, 148, 0, 12, 0, 50, 0, 48, 0, 0, 0, 12, 0, 12, 0, 12, 0, 2, 0, 2, 0, 8, 0, 0, 0, 4, 0, 4, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mas10 : mRow := [189750, 0, 310, 0, -330, 0, 30, 0, 42, 0, 22, 0, -10, 0, -10, 0, 0, 0, -2, 0, -6, 0, -6, 0, -6, 0, 6, 0, 0, 0, 0, 0, -2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mas11 : mRow := [627900, 0, 700, 0, 636, 0, -66, 0, 42, 0, -20, 0, 60, 0, 20, 0, -20, 0, -2, 0, -6, 0, 0, 0, 0, 0, -4, 0, -4, 0, -2, 0, -2, 0, 2, 0, 0, 0, 0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mas12 : mRow := [690690, 0, -1022, 0, 66, 0, 138, 0, -42, 0, -46, 0, 2, 0, 10, 0, -20, 0, 10, 0, 6, 0, 0, 0, 0, 0, 2, 0, -4, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mas13 : mRow := [753480, 0, 6984, 0, 200, 0, 882, 0, 72, 0, -24, 0, 200, 0, -24, 0, 80, 0, 18, 0, 8, 0, 14, 0, 14, 0, 8, 0, 0, 0, 2, 0, -6, 0, 0, 0, -2, 0, -2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0]
def mas14 : mRow := [966000, 0, -1680, 0, 240, 0, 390, 0, 0, 0, 16, 0, -80, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mas15 : mRow := [1289288, 0, 6216, 0, 968, 0, 434, 0, 98, 0, 136, 0, 40, 0, 8, 0, -2, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 10, 0, 2, 0, 0, 0, 0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mas16 : mRow := [1347500, 0, 3500, 0, -660, 0, -70, 0, -70, 0, -36, 0, -20, 0, 20, 0, 0, 0, 26, 0, -6, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -6, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1]
def mas17 : mRow := [1347500, 0, 3500, 0, -660, 0, -70, 0, -70, 0, -36, 0, -20, 0, 20, 0, 0, 0, 26, 0, -6, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -6, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1]
def mas18 : mRow := [1644500, 0, 3540, 0, 660, 0, -250, 0, 86, 0, 4, 0, 20, 0, -20, 0, 0, 0, 6, 0, 6, 0, -10, 0, -10, 0, 4, 0, 0, 0, 0, 0, -2, 0, -2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0]
def mas19 : mRow := [1743768, 0, 1944, 0, 792, 0, 0, 0, 54, 0, 24, 0, -72, 0, -8, 0, 18, 0, 0, 0, 6, 0, -2, 0, -2, 0, 0, 0, 2, 0, 4, 0, 0, 0, -2, 0, -2, 0, -2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0]
def mat1 : mRow := [48, 0, 16, 0, 0, 0, 12, 0, 0, 0, 0, 0, 8, 0, 0, 0, 8, 0, 4, 0, 0, 0, 6, 0, 6, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0]
def mat2 : mRow := [4048, 0, -16, 0, 0, 0, 52, 0, 16, 0, 0, 0, -8, 0, 0, 0, 8, 0, -4, 0, 0, 0, 2, 0, 2, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0]
def mat3 : mRow := [5152, 0, 352, 0, 0, 0, 112, 0, 16, 0, 0, 0, 48, 0, 0, 0, 32, 0, 16, 0, 0, 0, 14, 0, 14, 0, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0]
def mat4 : mRow := [9152, 0, 320, 0, 0, 0, 116, 0, -16, 0, 0, 0, 32, 0, 0, 0, 32, 0, -4, 0, 0, 0, 10, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, -4, 0, -4, 0, -2, 0, -2, 0, -2, 0, -2, 0]
def mat5 : mRow := [80960, 0, -320, 0, 0, 0, 140, 0, -16, 0, 0, 0, -32, 0, 0, 0, 0, 0, 4, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0]
def mat6 : mRow := [191360, 0, 3712, 0, 0, 0, 632, 0, -16, 0, 0, 0, 192, 0, 0, 0, 80, 0, 40, 0, 0, 0, 22, 0, 22, 0, 16, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0]
def mat7 : mRow := [340032, 0, -1344, 0, 0, 0, 228, 0, 0, 0, 0, 0, -32, 0, 0, 0, -8, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mat8 : mRow := [598000, 0, 1360, 0, 0, 0, 40, 0, 16, 0, 0, 0, 40, 0, 0, 0, 0, 0, -8, 0, 0, 0, -10, 0, -10, 0, 4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0]
def mat9 : mRow := [631488, 0, 5696, 0, 0, 0, 948, 0, 0, 0, 0, 0, 160, 0, 0, 0, 88, 0, -4, 0, 0, 0, 18, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mat10 : mRow := [703248, 0, 5040, 0, 0, 0, 420, 0, 0, 0, 0, 0, 88, 0, 0, 0, 48, 0, 12, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def mat11 : mRow := [776160, 0, 672, 0, 0, 0, 504, 0, 0, 0, 0, 0, -48, 0, 0, 0, 40, 0, -24, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 0]
def mat12 : mRow := [1578720, 0, -2144, 0, 0, 0, 12, 0, 96, 0, 0, 0, 80, 0, 0, 0, -40, 0, 4, 0, 0, 0, 10, 0, 10, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0]
def maAtlas : List mRow := [mam0, mam1, mam2, mam3, mam4, mam5, mam6, mam7, mam8, mam9, mam10, mam11, mam12, mam13, mam14, mam15, mam16, mam17, mam18, mam19, mam20, mam21, mam22, mam23, mam24, mam25]
def maPrinted : List mRow := [
  [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0],
  [46, 0, 14, 0, -2, 0, 10, 0, -2, 0, -2, 0, 6, 0, -2, 0, 6, 0, 2, 0, -2, 0, 4, 0, 4, 0, 2, 0, -2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0],
  [90, 0, -6, 0, 10, 0, 0, 0, 6, 0, -6, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -1, 1, -1, -1, -2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 1, -1, 1, 1, 0, 0, 0, 0, -1, 1, -1, -1, -2, 0, -2, 0],
  [90, 0, -6, 0, 10, 0, 0, 0, 6, 0, -6, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -1, -1, -1, 1, -2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 1, 1, 1, -1, 0, 0, 0, 0, -1, -1, -1, 1, -2, 0, -2, 0],
  [462, 0, 14, 0, -18, 0, -6, 0, 0, 0, -2, 0, -2, 0, 6, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 2, 0, 2, 0],
  [462, 0, 14, 0, -18, 0, -6, 0, 0, 0, -2, 0, -2, 0, 6, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 2, 0, 2, 0],
  [504, 0, 56, 0, 24, 0, 18, 0, 0, 0, 8, 0, 8, 0, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, -2, 0, -2, 0],
  [506, 0, 26, 0, -22, 0, 20, 0, 2, 0, -6, 0, 2, 0, 2, 0, 6, 0, -4, 0, 2, 0, 2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0],
  [966, 0, 70, 0, 6, 0, 12, 0, 0, 0, 6, 0, 6, 0, 6, 0, -4, 0, 4, 0, 0, 0, 0, 0, 0, 0, -2, 0, -4, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1540, 0, -28, 0, 20, 0, 10, 0, -14, 0, 4, 0, -4, 0, -4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1],
  [1540, 0, -28, 0, 20, 0, 10, 0, -14, 0, 4, 0, -4, 0, -4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1],
  [1980, 0, -36, 0, -20, 0, 0, 0, 6, 0, 12, 0, 4, 0, -4, 0, 0, 0, 0, 0, -2, 0, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 1, -1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 2, 0, 2, 0],
  [1980, 0, -36, 0, -20, 0, 0, 0, 6, 0, 12, 0, 4, 0, -4, 0, 0, 0, 0, 0, -2, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, -1, -1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 2, 0, 2, 0],
  [2070, 0, 54, 0, 70, 0, 0, 0, 12, 0, 6, 0, -2, 0, 6, 0, 0, 0, 0, 0, 4, 0, -2, 0, -2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0],
  [2070, 0, -42, 0, -10, 0, 0, 0, -6, 0, 6, 0, 6, 0, -2, 0, 0, 0, 0, 0, 2, 0, -2, 2, -2, -2, -2, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0],
  [2070, 0, -42, 0, -10, 0, 0, 0, -6, 0, 6, 0, 6, 0, -2, 0, 0, 0, 0, 0, 2, 0, -2, -2, -2, 2, -2, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0],
  [2530, 0, 98, 0, -30, 0, 10, 0, 16, 0, -14, 0, 2, 0, -6, 0, 0, 0, 2, 0, 0, 0, -4, 0, -4, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0],
  [3542, 0, -42, 0, 22, 0, 32, 0, 14, 0, 6, 0, -10, 0, -2, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [4048, 0, 16, 0, 48, 0, -2, 0, 16, 0, 16, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 2, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 2, 0, 2, 0, -2, 0, -2, 0, 2, 0, 2, 0, 0, 0, 0, 0],
  [4554, 0, 42, 0, -38, 0, 0, 0, 12, 0, -6, 0, 2, 0, -6, 0, -6, 0, 0, 0, 4, 0, 4, 0, 4, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0],
  [6624, 0, 96, 0, 32, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, -4, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0],
  [7040, 0, 128, 0, 0, 0, 20, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 2, 0, 2, 0],
  [10626, 0, 98, 0, 18, 0, -30, 0, 0, 0, 2, 0, -6, 0, -6, 0, 6, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [11088, 0, -112, 0, 48, 0, 18, 0, 0, 0, -16, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0],
  [11592, 0, -56, 0, 72, 0, -18, 0, 0, 0, -8, 0, 8, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [20790, 0, -42, 0, -90, 0, 0, 0, 0, 0, 6, 0, -2, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0]]
def claim_2 : Prop := maPrinted = maAtlas
theorem prove_claim_2 : claim_2 := by rfl

def claim_94 : Prop := mLin [(1, mam1)] =
    mLin [(1, mat1), (-1, mas0)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_94 : claim_94 := by
  unfold claim_94
  decide +kernel

def claim_95 : Prop := mLin [(1, mam2), (1, mam3)] =
    mLin [(37, mas14), (39, mas13), (28, mat10), (1, mas12), (12, mas11), (23, mat8), (1, mas10), (25, mas9), (2, mas5), (194, mat4), (24, mat3), (18, mas3), (269, mat1), (-28, mas18), (-11, mat12), (-42, mat9), (-44, mat6), (-9, mas8), (-100, mat5), (-18, mas7), (-78, mas6), (-144, mas2), (-218, mas1), (-155, mas0)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_95 : claim_95 := by
  unfold claim_95
  decide +kernel

def claim_96 : Prop := mLin [(1, mam4), (1, mam5)] =
    mLin [(14, mas13), (11, mat10), (15, mas12), (4, mas11), (6, mat8), (15, mas10), (8, mas9), (105, mat4), (14, mat3), (64, mas3), (121, mat1), (-10, mas18), (-4, mat12), (-15, mat9), (-15, mat6), (-20, mas8), (-12, mat5), (-20, mas7), (-13, mas6), (-97, mas2), (-49, mas1), (-27, mas0)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_96 : claim_96 := by
  unfold claim_96
  decide +kernel

def claim_97 : Prop := mLin [(1, mam6)] =
    mLin [(1, mas2), (1, mas0), (-2, mat1)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_97 : claim_97 := by
  unfold claim_97
  decide +kernel

def claim_98 : Prop := mLin [(1, mam7)] =
    mLin [(1, mas1), (1, mas0), (-1, mat1)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_98 : claim_98 := by
  unfold claim_98
  decide +kernel

def claim_99 : Prop := mLin [(1, mam8)] =
    mLin [(8, mas14), (14, mas13), (11, mat10), (7, mas12), (4, mas11), (6, mat8), (7, mas10), (8, mas9), (89, mat4), (14, mat3), (32, mas3), (121, mat1), (-10, mas18), (-4, mat12), (-15, mat9), (-15, mat6), (-12, mas8), (-28, mat5), (-12, mas7), (-21, mas6), (-81, mas2), (-73, mas1), (-51, mas0)]
theorem refute_claim_99 : ¬ claim_99 := by
  intro he
  have h := congrArg List.head? he
  revert h
  decide +kernel

def claim_100 : Prop := mLin [(1, mam9)] =
    mLin [(36, mas14), (41, mas13), (33, mat10), (6, mas12), (12, mas11), (25, mat8), (6, mas10), (25, mas9), (258, mat4), (50, mat3), (55, mas3), (353, mat1), (-30, mas18), (-12, mat12), (-1, mas17), (-43, mat9), (-45, mat6), (-29, mas8), (-100, mat5), (-32, mas7), (-86, mas6), (-2, mas5), (-226, mas2), (-256, mas1), (-182, mas0)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_100 : claim_100 := by
  unfold claim_100
  decide +kernel

def claim_101 : Prop := mLin [(1, mam10)] =
    mLin [(1, mas17), (1, mas14), (41, mas13), (39, mas12), (25, mat9), (12, mas11), (23, mat8), (39, mas10), (27, mas9), (2, mas5), (307, mat4), (40, mat3), (181, mas3), (343, mat1), (-28, mas18), (-12, mat12), (-41, mat9), (-47, mat6), (-52, mas8), (-31, mat5), (-61, mas7), (-49, mas6), (-278, mas2), (-155, mas1), (-85, mas0)]
theorem refute_claim_101 : ¬ claim_101 := by
  intro he
  have h := congrArg List.head? he
  revert h
  decide +kernel

def claim_102 : Prop := mLin [(1, mam11), (1, mam12)] =
    mLin [(5, mas14), (6, mas13), (4, mat10), (2, mas12), (2, mas11), (2, mat8), (3, mas10), (4, mas9), (1, mas5), (44, mat4), (7, mat3), (12, mas3), (66, mat1), (-4, mas8), (-4, mas18), (-2, mat12), (-6, mat9), (-7, mat6), (-16, mat5), (-6, mas7), (-13, mas6), (-44, mas2), (-46, mas1), (-33, mas0)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_102 : claim_102 := by
  unfold claim_102
  decide +kernel

def claim_103 : Prop := mLin [(1, mam13), (1, mam20)] =
    mLin [(12, mas18), (5, mat12), (17, mat9), (20, mat6), (22, mas8), (18, mat5), (25, mas7), (25, mas6), (125, mas2), (82, mas1), (51, mas0), (-3, mas14), (-17, mas13), (-12, mat10), (-14, mas12), (-5, mas11), (-10, mat8), (-14, mas10), (-11, mas9), (-133, mat4), (-23, mat3), (-69, mas3), (-159, mat1)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_103 : claim_103 := by
  unfold claim_103
  decide +kernel

def claim_104 : Prop := mLin [(1, mam14), (1, mam15)] =
    mLin [(22, mas18), (10, mat12), (31, mat9), (36, mat6), (53, mas8), (24, mat5), (55, mas7), (44, mas6), (1, mas5), (270, mas2), (150, mas1), (87, mas0), (-32, mas13), (-22, mat10), (-33, mas12), (-10, mas11), (-17, mat8), (-34, mas10), (-20, mas9), (-278, mat4), (-50, mat3), (-161, mas3), (-321, mat1)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_104 : claim_104 := by
  unfold claim_104
  decide +kernel

def claim_105 : Prop := mLin [(1, mam16)] =
    mLin [(12, mas18), (5, mat12), (17, mat9), (19, mat6), (19, mas8), (28, mat5), (20, mas7), (1, mas5), (30, mas6), (116, mas2), (94, mas1), (63, mas0), (-8, mas14), (-17, mas13), (-12, mat10), (-9, mas12), (-10, mat8), (-5, mas11), (-9, mas10), (-11, mas9), (-125, mat4), (-23, mat3), (-51, mas3), (-158, mat1)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_105 : claim_105 := by
  unfold claim_105
  decide +kernel

def claim_106 : Prop := mLin [(1, mam17)] =
    mLin [(1, mas3)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_106 : claim_106 := by
  unfold claim_106
  decide +kernel

def claim_107 : Prop := mLin [(1, mam18)] =
    mLin [(14, mas13), (10, mat10), (14, mas12), (4, mas11), (8, mat8), (14, mas10), (9, mas9), (110, mat4), (18, mat3), (65, mas3), (124, mat1), (-10, mas18), (-4, mat12), (-14, mat9), (-16, mat6), (-21, mas8), (-10, mat5), (-22, mas7), (-16, mas6), (-1, mas5), (-102, mas2), (-53, mas1), (-30, mas0)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_107 : claim_107 := by
  unfold claim_107
  decide +kernel

def claim_108 : Prop := mLin [(1, mam19), (1, mam20)] =
    mLin [(12, mas18), (5, mat12), (18, mat9), (19, mat6), (21, mas8), (16, mat5), (23, mas7), (21, mas6), (111, mas2), (65, mas1), (38, mas0), (-2, mas14), (-17, mas13), (-12, mat10), (-15, mas12), (-5, mas11), (-10, mat8), (-15, mas10), (-11, mas9), (-124, mat4), (-17, mat3), (-69, mas3), (-141, mat1)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_108 : claim_108 := by
  unfold claim_108
  decide +kernel

def claim_109 : Prop := mLin [(2, mam20)] =
    mLin [(30, mas14), (39, mas13), (28, mat10), (11, mas12), (12, mas11), (22, mat8), (11, mas10), (25, mas9), (244, mat4), (40, mat3), (67, mas3), (326, mat1), (-28, mas18), (-12, mat12), (-40, mat9), (-44, mat6), (-26, mas8), (-90, mat5), (-33, mas7), (-76, mas6), (-211, mas2), (-229, mas1), (-158, mas0)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_109 : claim_109 := by
  unfold claim_109
  decide +kernel

def claim_110 : Prop := mLin [(1, mam21)] =
    mLin [(1, mat4), (4, mat1), (-2, mas2), (-2, mas1), (-2, mas0)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_110 : claim_110 := by
  unfold claim_110
  decide +kernel

def claim_111 : Prop := mLin [(1, mam22)] =
    mLin [(5, mas18), (2, mat12), (7, mat9), (7, mat6), (12, mas8), (5, mat5), (11, mas7), (8, mas6), (1, mas5), (54, mas2), (27, mas1), (15, mas0), (-7, mas13), (-5, mat10), (-7, mas12), (-2, mas11), (-4, mat8), (-7, mas10), (-4, mas9), (-57, mat4), (-10, mat3), (-34, mas3), (-64, mat1)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_111 : claim_111 := by
  unfold claim_111
  decide +kernel

def claim_112 : Prop := mLin [(1, mam23)] =
    mLin [(1, mas14), (6, mas13), (4, mat10), (6, mas12), (2, mas11), (2, mat8), (6, mas10), (4, mas9), (46, mat4), (7, mat3), (24, mas3), (58, mat1), (-4, mas18), (-2, mat12), (-6, mat9), (-7, mat6), (-7, mas8), (-8, mat5), (-8, mas7), (-8, mas6), (-44, mas2), (-30, mas1), (-19, mas0)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_112 : claim_112 := by
  unfold claim_112
  decide +kernel

def claim_113 : Prop := mLin [(1, mam24)] =
    mLin [(8, mas14), (10, mas13), (7, mat10), (2, mas12), (3, mas11), (6, mat8), (2, mas10), (6, mas9), (68, mat4), (14, mat3), (18, mas3), (95, mat1), (-7, mas18), (-3, mat12), (-10, mat9), (-11, mat6), (-8, mas8), (-23, mat5), (-9, mas7), (-21, mas6), (-64, mas2), (-67, mas1), (-48, mas0)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_113 : claim_113 := by
  unfold claim_113
  decide +kernel

def claim_114 : Prop := mLin [(1, mam25)] =
    mLin [(41, mas13), (29, mat10), (41, mas12), (12, mas11), (24, mat8), (41, mas10), (26, mas9), (318, mat4), (45, mat3), (191, mas3), (346, mat1), (-29, mas18), (-12, mat12), (-42, mat9), (-46, mat6), (-59, mas8), (-29, mat5), (-64, mas7), (-49, mas6), (-287, mas2), (-149, mas1), (-78, mas0)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_114 : claim_114 := by
  unfold claim_114
  decide +kernel

def claim_115 : Prop := mLin [(1, mat2), (1, mat1)] =
    mLin [(1, mas3), (1, mas1), (1, mas0)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_115 : claim_115 := by
  unfold claim_115
  decide +kernel

def claim_116 : Prop := mLin [(1, mat5), (1, mat4), (1, mas3), (1, mas0)] =
    mLin [(1, mas7), (1, mas4), (1, mas2)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_116 : claim_116 := by
  unfold claim_116
  decide +kernel

def claim_117 : Prop := mLin [(1, mat11), (1, mat3)] =
    mLin [(1, mat8), (1, mat5), (1, mas7), (1, mas4), (2, mat2), (1, mas2), (1, mas1), (1, mat1)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_117 : claim_117 := by
  unfold claim_117
  decide +kernel

def claim_118 : Prop := mLin [(1, mas14), (1, mas8)] =
    mLin [(1, mat8), (1, mat7), (1, mas7), (2, mas4), (1, mat2), (1, mas2), (2, mas1)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_118 : claim_118 := by
  unfold claim_118
  decide +kernel

def claim_119 : Prop := mLin [(1, mat8), (1, mat7), (1, mas2)] =
    mLin [(1, mas12), (1, mas10), (1, mas6), (1, mas3), (1, mat1)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_119 : claim_119 := by
  unfold claim_119
  decide +kernel

def claim_120 : Prop := mLin [(1, mas19), (1, mas8)] =
    mLin [(1, mas18), (2, mas7), (2, mas4), (1, mas2), (2, mas1)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_120 : claim_120 := by
  unfold claim_120
  decide +kernel

def claim_121 : Prop := mLin [(1, mat6), (4, mat4), (3, mat3), (24535, mat2), (24541, mat1)] =
    mLin [(2, mas8), (2, mas5), (24533, mas3), (6, mas2), (24537, mas1), (24537, mas0)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_121 : claim_121 := by
  unfold claim_121
  decide +kernel

def claim_122 : Prop := mLin [(85, mas14), (88, mas13), (62, mat10), (4, mas12), (26, mas11), (50, mat8), (4, mas10), (56, mas9), (516, mat4), (97, mat3), (72, mas3), (754, mat1)] =
    mLin [(62, mas18), (26, mat12), (90, mat9), (99, mat6), (41, mas8), (234, mat5), (53, mas7), (190, mas6), (453, mas2), (582, mas1), (428, mas0)]
set_option maxHeartbeats 2500000 in
theorem prove_claim_122 : claim_122 := by
  unfold claim_122
  decide +kernel

/- Class references are zero based. M24 columns in the order of Table 1;
Co1 columns follow ATLAS order within each order block. Power maps
and embedding fusions are the ones in CTblLib (see the accompanying text). -/
def maOrders : List ℕ := [1, 2, 2, 3, 3, 4, 4, 4, 5, 6, 6, 7, 7, 8, 10, 11, 12, 12, 14, 14, 15, 15, 21, 21, 23, 23]
def maH : List ℕ := [1, 1, 2, 1, 3, 2, 1, 4, 1, 1, 6, 1, 1, 1, 2, 1, 2, 12, 1, 1, 1, 1, 3, 3, 1, 1]
def maCenters : List ℕ := [244823040, 21504, 7680, 1080, 504, 384, 128, 96, 60, 24, 24, 42, 42, 16, 20, 11, 12, 12, 14, 14, 15, 15, 21, 21, 23, 23]
def maMtoLocal : List ℕ := [0, 3, 9, 14, 18, 20, 26, 33, 37, 40, 46, 49, 51, 53, 57, 60, 62, 66, 68, 70, 72, 74, 76, 77, 78, 79]
def maLocalToCo : List ℕ := [0, 1, 3, 1, 3, 8, 9, 11, 10, 3, 2, 9, 11, 13, 5, 21, 19, 23, 7, 25, 11, 9, 29, 28, 13, 31, 10, 11, 30, 31, 13, 29, 32, 13, 31, 12, 33, 15, 40, 42, 21, 23, 48, 50, 53, 52, 25, 24, 56, 27, 59, 27, 59, 32, 33, 66, 65, 42, 39, 71, 43, 76, 53, 81, 50, 83, 56, 55, 59, 86, 59, 86, 63, 91, 63, 91, 75, 75, 77, 78]
def maClassIDs : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100]
def maT5 : List ℕ := [0, 1, 3, 5, 7, 11, 10, 13, 15, 21, 25, 27, 27, 32, 42, 43, 53, 56, 58, 59, 63, 63, 75, 75, 77, 78]
def maG {α : Type} [Inhabited α] (l : List α) (i : ℕ) := l[i]?.getD default
def claim_18 : Prop := maMtoLocal.map (fun j => maG maClassIDs (maG maLocalToCo j)) = maT5
theorem refute_claim_18 : ¬ claim_18 := by
  intro e
  have h := congrArg (fun a => maG a 18) e
  revert h
  decide +kernel
def maC0 : List ℕ := [1, 276, 299, 1771, 8855, 17250, 27300, 37674, 44275, 80730, 94875, 313950, 345345, 376740, 483000, 644644, 673750, 673750, 822250, 871884, 1434510, 1450449, 1771000, 1821600, 2055625, 2417415, 2464749, 2464749, 2816856, 2877875, 4100096, 5494125, 5801796, 7628985, 9221850, 9669660, 12432420, 16347825, 20083140, 21049875, 21528000, 21579129, 23244375, 24174150, 24667500, 24794000, 25900875, 31574400, 40166280, 40370176, 44013375, 46621575, 51571520, 55255200, 57544344, 60435375, 65270205, 66602250, 77702625, 83720000, 85250880, 91547820, 100725625, 106142400, 109882500, 150732800, 163478250, 184184000, 185912496, 185955000, 191102976, 201451250, 205395750, 207491625, 210974400, 215547904, 219648000, 241741500, 247235625, 251756505, 257857600, 259008750, 267014475, 280280000, 292953024, 299710125, 302176875, 309429120, 326956500, 360062976, 387317700, 402902500, 464257024, 469945476, 469945476, 483483000, 502078500, 503513010, 504627200, 522161640, 551675124]
def maSpin : List ℕ := [24, 2024, 2576, 4576, 40480, 95680, 170016, 299000, 315744, 351624, 388080, 789360, 1841840, 1937520, 4004000, 5051904, 6446440, 6446440, 7104240, 9152000, 9152000, 11051040, 13156000, 15002624, 15002624, 15471456, 16170000, 16170000, 17050176, 17310720, 18987696, 19734000, 34155000, 40370176, 40370176, 44204160, 49335000, 50519040, 51571520, 59153976, 59153976, 59153976, 62790000, 67358720, 106260000, 112519680, 139243104, 161161000, 190417920, 210496000, 215547904, 230230000, 247543296, 282906624, 287006720, 313524224, 342752256, 351624000, 394680000, 464143680, 485760000, 517899096, 557865000, 655360000, 805805000, 1021620600]
def maInsert (e : ℕ × Bool) : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => [e]
  | h :: t => if e.1 ≤ h.1 then e :: h :: t else h :: maInsert e t
def maSort : List (ℕ × Bool) := (((maC0.map fun n => (n,false)) ++
    (maSpin.map fun n => (n,true))).filter fun e => e.1 < 1000000).foldr maInsert []
def claim_19 : Prop := maSort = [(1,false), (24,true), (276,false), (299,false), (1771,false),
    (2024,true), (2576,true), (4576,true), (8855,false), (17250,false), (27300,false), (37674,false),
    (40480,true), (44275,false), (80730,false), (94875,false), (95680,true), (170016,true),
    (299000,true), (313950,false), (315744,true), (345345,false), (351624,true), (376740,false),
    (388080,true), (483000,false), (644644,false), (673750,false), (673750,false), (789360,true),
    (822250,false), (871884,false)]
set_option maxHeartbeats 1500000 in
theorem prove_claim_19 : claim_19 := by unfold claim_19; decide +kernel
def maLevel (v : mRow) := ([0,1,2,3,4,5,6,7,8,9,10,13,14,16,17] : List ℕ).foldl
  (fun z j => if maG v (2*j) = 0 ∧ maG v (2*j+1) = 0 then z else
    Nat.lcm z (maG maOrders j * maG maH j)) (1:ℕ)
def maInd (d : ℕ) : ℕ := ([2,3,5,7,11,13,17,19,23] : List ℕ).foldl
  (fun z p => if d % p = 0 then z / p * (p+1) else z) d
def maT4Irreps := [mam0,mam1,mam6,mam7,mam8,mam13,mam16,mam17,mam18,mam19,
  mam20,mam21,mam22,mam23,mam24,mam25]
def maT4N : List ℕ := [720,720,120,720,240,144,144,720,360,720,180,18,240,120,120,16]
def maT4Index : List ℕ := [288,288,48,288,96,48,48,288,144,288,72,6,96,48,48,48]
def claim_12 : Prop := maT4Irreps.map maLevel = maT4N ∧
  maT4N.map maInd = maT4Index.map (fun n => n * 6)
theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  have e := congrArg List.getLast? h.2
  revert e
  decide +kernel
theorem maCorrected4 : maT4Irreps.map maLevel = maT4N ∧
    maT4N.map maInd = ([288,288,48,288,96,48,48,288,144,288,72,6,96,48,48,4] : List ℕ).map
      (fun n => n*6) := by decide +kernel

theorem maRestriction0 : mas0 = mLin [(1, mam0)] := by decide +kernel
theorem maRestriction1 : mas1 = mLin [(1, mam1), (1, mam7)] := by decide +kernel
theorem maRestriction2 : mas2 = mLin [(1, mam0), (2, mam1), (1, mam6)] := by decide +kernel
theorem maRestriction3 : mas3 = mLin [(1, mam17)] := by decide +kernel
theorem maRestriction4 : mas4 = mLin [(1, mam9), (1, mam10), (1, mam17), (1, mam23)] := by decide +kernel
theorem maRestriction5 : mas5 = mLin [(3, mam0), (5, mam1), (5, mam6), (2, mam7), (3, mam8), (1, mam13), (2, mam16), (1, mam20), (2, mam21)] := by decide +kernel
theorem maRestriction6 : mas6 = mLin [(1, mam1), (3, mam6), (1, mam7), (1, mam8), (1, mam13), (1, mam16), (1, mam18), (1, mam20), (2, mam21), (1, mam22), (1, mam24)] := by decide +kernel
theorem maRestriction7 : mas7 = mLin [(1, mam6), (2, mam7), (2, mam17), (2, mam21), (1, mam23), (2, mam25)] := by decide +kernel
theorem maRestriction8 : mas8 = mLin [(1, mam0), (4, mam1), (4, mam6), (5, mam7), (2, mam8), (3, mam16), (1, mam17), (1, mam19), (1, mam20), (4, mam21), (1, mam22), (1, mam25)] := by decide +kernel
theorem maRestriction9 : mas9 = mLin [(4, mam0), (6, mam1), (9, mam6), (2, mam7), (7, mam8), (3, mam13), (5, mam16), (1, mam18), (1, mam19), (4, mam20), (6, mam21), (3, mam22), (1, mam25)] := by decide +kernel
theorem maRestriction10 : mas10 = mLin [(1, mam11), (1, mam12), (2, mam16), (1, mam17), (1, mam18), (1, mam19), (1, mam20), (2, mam21), (2, mam22), (1, mam23), (1, mam24), (5, mam25)] := by decide +kernel
theorem maRestriction11 : mas11 = mLin [(1, mam2), (1, mam3), (1, mam6), (3, mam8), (1, mam11), (1, mam12), (3, mam13), (1, mam14), (1, mam15), (2, mam16), (1, mam17), (4, mam18), (3, mam19), (6, mam20), (5, mam21), (7, mam22), (7, mam23), (10, mam24), (11, mam25)] := by decide +kernel
theorem maRestriction12 : mas12 = mLin [(1, mam8), (2, mam9), (2, mam10), (1, mam11), (1, mam12), (1, mam13), (2, mam14), (2, mam15), (1, mam16), (3, mam17), (2, mam18), (3, mam19), (4, mam20), (4, mam21), (5, mam22), (11, mam23), (8, mam24), (15, mam25)] := by decide +kernel
theorem maRestriction13 : mas13 = mLin [(3, mam0), (9, mam1), (13, mam6), (9, mam7), (10, mam8), (6, mam13), (14, mam16), (3, mam17), (4, mam18), (7, mam19), (11, mam20), (18, mam21), (10, mam22), (3, mam23), (5, mam24), (11, mam25)] := by decide +kernel
theorem maRestriction14 : mas14 = mLin [(1, mam7), (4, mam9), (4, mam10), (2, mam11), (2, mam12), (2, mam13), (2, mam14), (2, mam15), (1, mam16), (9, mam17), (4, mam18), (3, mam19), (5, mam20), (6, mam21), (7, mam22), (15, mam23), (10, mam24), (21, mam25)] := by decide +kernel
theorem maRestriction15 : mas15 = mLin [(2, mam0), (2, mam1), (9, mam6), (3, mam7), (10, mam8), (1, mam9), (1, mam10), (1, mam11), (1, mam12), (10, mam13), (10, mam16), (6, mam17), (9, mam18), (8, mam19), (16, mam20), (19, mam21), (19, mam22), (9, mam23), (11, mam24), (22, mam25)] := by decide +kernel
theorem maRestriction16 : mas16 = mLin [(1, mam1), (3, mam4), (3, mam5), (2, mam6), (1, mam7), (5, mam8), (2, mam9), (1, mam10), (1, mam11), (1, mam12), (3, mam13), (1, mam14), (1, mam15), (8, mam16), (2, mam17), (4, mam18), (8, mam19), (13, mam20), (14, mam21), (19, mam22), (10, mam23), (12, mam24), (29, mam25)] := by decide +kernel
theorem maRestriction17 : mas17 = mLin [(1, mam1), (3, mam4), (3, mam5), (2, mam6), (1, mam7), (5, mam8), (1, mam9), (2, mam10), (1, mam11), (1, mam12), (3, mam13), (1, mam14), (1, mam15), (8, mam16), (2, mam17), (4, mam18), (8, mam19), (13, mam20), (14, mam21), (19, mam22), (10, mam23), (12, mam24), (29, mam25)] := by decide +kernel
theorem maRestriction18 : mas18 = mLin [(1, mam4), (1, mam5), (3, mam6), (4, mam8), (1, mam9), (1, mam10), (2, mam11), (2, mam12), (8, mam13), (2, mam14), (2, mam15), (9, mam16), (3, mam17), (9, mam18), (9, mam19), (15, mam20), (15, mam21), (24, mam22), (14, mam23), (20, mam24), (31, mam25)] := by decide +kernel
theorem maRestriction19 : mas19 = mLin [(1, mam4), (1, mam5), (2, mam6), (1, mam7), (2, mam8), (3, mam9), (3, mam10), (2, mam11), (2, mam12), (8, mam13), (2, mam14), (2, mam15), (6, mam16), (8, mam17), (9, mam18), (8, mam19), (14, mam20), (15, mam21), (23, mam22), (18, mam23), (20, mam24), (34, mam25)] := by decide +kernel
theorem maRestriction20 : mat1 = mLin [(1, mam0), (1, mam1)] := by decide +kernel
theorem maRestriction21 : mat2 = mLin [(1, mam7), (1, mam17)] := by decide +kernel
theorem maRestriction22 : mat3 = mLin [(2, mam0), (3, mam1), (2, mam6), (1, mam7), (1, mam8), (1, mam16)] := by decide +kernel
theorem maRestriction23 : mat4 = mLin [(2, mam1), (2, mam6), (2, mam7), (1, mam21)] := by decide +kernel
theorem maRestriction24 : mat5 = mLin [(1, mam9), (1, mam10), (2, mam17), (1, mam21), (2, mam23), (2, mam25)] := by decide +kernel
theorem maRestriction25 : mat6 = mLin [(4, mam0), (9, mam1), (10, mam6), (5, mam7), (7, mam8), (2, mam13), (7, mam16), (2, mam19), (4, mam20), (8, mam21), (2, mam22), (2, mam25)] := by decide +kernel
theorem maRestriction26 : mat7 = mLin [(2, mam9), (2, mam10), (1, mam11), (1, mam12), (1, mam14), (1, mam15), (4, mam17), (1, mam18), (1, mam19), (1, mam20), (1, mam21), (1, mam22), (7, mam23), (3, mam24), (8, mam25)] := by decide +kernel
theorem maRestriction27 : mat8 = mLin [(2, mam6), (1, mam7), (2, mam8), (1, mam11), (1, mam12), (2, mam13), (1, mam14), (1, mam15), (4, mam16), (1, mam17), (3, mam18), (3, mam19), (5, mam20), (7, mam21), (7, mam22), (5, mam23), (7, mam24), (12, mam25)] := by decide +kernel
theorem maRestriction28 : mat9 = mLin [(2, mam0), (8, mam1), (12, mam6), (10, mam7), (8, mam8), (4, mam13), (10, mam16), (4, mam17), (3, mam18), (5, mam19), (9, mam20), (17, mam21), (7, mam22), (3, mam23), (3, mam24), (10, mam25)] := by decide +kernel
theorem maRestriction29 : mat10 = mLin [(1, mam0), (4, mam1), (1, mam4), (1, mam5), (8, mam6), (5, mam7), (7, mam8), (4, mam13), (9, mam16), (2, mam17), (3, mam18), (5, mam19), (9, mam20), (14, mam21), (11, mam22), (3, mam23), (5, mam24), (12, mam25)] := by decide +kernel
theorem maRestriction30 : mat11 = mLin [(1, mam1), (2, mam6), (5, mam7), (1, mam8), (2, mam9), (2, mam10), (1, mam11), (1, mam12), (2, mam13), (1, mam14), (1, mam15), (3, mam16), (8, mam17), (3, mam18), (3, mam19), (5, mam20), (10, mam21), (7, mam22), (9, mam23), (7, mam24), (16, mam25)] := by decide +kernel
theorem maRestriction31 : mat12 = mLin [(1, mam2), (1, mam3), (2, mam8), (2, mam9), (2, mam10), (5, mam11), (5, mam12), (2, mam13), (5, mam14), (5, mam15), (2, mam16), (6, mam17), (7, mam18), (9, mam19), (9, mam20), (7, mam21), (13, mam22), (21, mam23), (21, mam24), (34, mam25)] := by decide +kernel
def maSmallMatrix : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    [3, 5, 0, 0, 0, 0, 5, 2, 3, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 1, 2, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 3, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 2, 1, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 1, 0, 2],
    [1, 4, 0, 0, 0, 0, 4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 1, 4, 1, 0, 0, 1],
    [4, 6, 0, 0, 0, 0, 9, 2, 7, 0, 0, 0, 0, 3, 0, 0, 5, 0, 1, 1, 4, 6, 3, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 1, 1, 1, 1, 2, 2, 1, 1, 5],
    [0, 0, 1, 1, 0, 0, 1, 0, 3, 0, 0, 1, 1, 3, 1, 1, 2, 1, 4, 3, 6, 5, 7, 7, 10, 11],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 1, 1, 2, 2, 1, 3, 2, 3, 4, 4, 5, 11, 8, 15],
    [3, 9, 0, 0, 0, 0, 13, 9, 10, 0, 0, 0, 0, 6, 0, 0, 14, 3, 4, 7, 11, 18, 10, 3, 5, 11],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 4, 2, 2, 2, 2, 2, 1, 9, 4, 3, 5, 6, 7, 15, 10, 21],
    [2, 2, 0, 0, 0, 0, 9, 3, 10, 1, 1, 1, 1, 10, 0, 0, 10, 6, 9, 8, 16, 19, 19, 9, 11, 22],
    [0, 1, 0, 0, 3, 3, 2, 1, 5, 2, 1, 1, 1, 3, 1, 1, 8, 2, 4, 8, 13, 14, 19, 10, 12, 29],
    [0, 1, 0, 0, 3, 3, 2, 1, 5, 1, 2, 1, 1, 3, 1, 1, 8, 2, 4, 8, 13, 14, 19, 10, 12, 29],
    [0, 0, 0, 0, 1, 1, 3, 0, 4, 1, 1, 2, 2, 8, 2, 2, 9, 3, 9, 9, 15, 15, 24, 14, 20, 31],
    [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 3, 2, 2, 8, 2, 2, 6, 8, 9, 8, 14, 15, 23, 18, 20, 34],
    [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 3, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 2, 0, 2],
    [4, 9, 0, 0, 0, 0, 10, 5, 7, 0, 0, 0, 0, 2, 0, 0, 7, 0, 0, 2, 4, 8, 2, 0, 0, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 0, 1, 1, 0, 4, 1, 1, 1, 1, 1, 7, 3, 8],
    [0, 0, 0, 0, 0, 0, 2, 1, 2, 0, 0, 1, 1, 2, 1, 1, 4, 1, 3, 3, 5, 7, 7, 5, 7, 12],
    [2, 8, 0, 0, 0, 0, 12, 10, 8, 0, 0, 0, 0, 4, 0, 0, 10, 4, 3, 5, 9, 17, 7, 3, 3, 10],
    [1, 4, 0, 0, 1, 1, 8, 5, 7, 0, 0, 0, 0, 4, 0, 0, 9, 2, 3, 5, 9, 14, 11, 3, 5, 12],
    [0, 1, 0, 0, 0, 0, 2, 5, 1, 2, 2, 1, 1, 2, 1, 1, 3, 8, 3, 3, 5, 10, 7, 9, 7, 16],
    [0, 0, 1, 1, 0, 0, 0, 0, 2, 2, 2, 5, 5, 2, 5, 5, 2, 6, 7, 9, 9, 7, 13, 21, 21, 34]]
def maSmallDimensions : List ℕ := maC0.take 20 ++ maSpin.take 12
def maContains45 := ((List.range 32).filter (fun i => decide (
    maG (maG maSmallMatrix i) 2 ≠ 0 ∨ maG (maG maSmallMatrix i) 3 ≠ 0))).map
    (fun i => (maG maSmallDimensions i, decide (20 ≤ i)))
def maGivenLift : List (ℤ × ℕ) := [(37, 14), (39, 13), (28, 29), (1, 12), (12, 11), (23, 27), (1, 10), (25, 9), (2, 5), (194, 23), (24, 22), (18, 3), (269, 20), (-28, 18), (-11, 31), (-42, 28), (-44, 25), (-9, 8), (-100, 24), (-18, 7), (-78, 6), (-144, 2), (-218, 1), (-155, 0)]
def maLiftSize := (maGivenLift.map (fun u => Int.natAbs u.1 * maG maSmallDimensions u.2)).sum
def claim_124 : Prop := maContains45 = [(313950,false), (789360,true)] ∧
  maLiftSize > 100000000000
theorem refute_claim_124 : ¬ claim_124 := by
  intro h
  have u := h.2
  revert u
  decide +kernel
theorem maGivenExample : maContains45 = [(313950,false), (789360,true)] ∧
    maLiftSize = 113069118 := by decide +kernel



/- All q-series below use exact integers after a common scaling of 4324320.
For an eta product, remove the q-power first. A positive entry m contributes
the factors (1-q^(jm)); a negative entry -m contributes their inverses.
No factor of degree greater than the requested coefficient is needed. -/
def maScale : ℤ := 4324320
def maShift (k : ℕ) (v : List ℤ) : List ℤ := (List.replicate k 0 ++ v).take v.length
def maPlus (v w : List ℤ) := List.zipWith (· + ·) v w
def maMulFactor (k : ℕ) (inv : Bool) (v : List ℤ) : List ℤ :=
  if inv then (List.range (v.length / k)).foldl (fun w _ => maPlus v (maShift k w)) v
  else List.zipWith (· - ·) v (maShift k v)
def maEuler (xs : List ℤ) (v : List ℤ) : List ℤ :=
  xs.foldl (fun w x => (List.range ((v.length - 1) / x.natAbs)).foldl
      (fun z i => maMulFactor (x.natAbs*(i+1)) (decide (x<0)) z) w) v
def maEta (s : ℕ) (xs : List ℤ) (n : ℕ) : ℤ :=
  if n < s then 0 else (maEuler xs (1 :: List.replicate (n-s) 0)).getLast?.getD 0
def maSig (n : ℕ) : ℤ :=
  ((List.range n).map fun j => if n % (j+1) = 0 then (j:ℤ)+1 else 0).sum
def maE2 (n : ℕ) : ℤ := if n = 0 then 1 else -24 * maSig n
def maDil (d n : ℕ) : ℤ := if n % d = 0 then maE2 (n/d) else 0
/- Numerator before division by d-1; 0 = left of (2.12),
1 = usual normalized series from the references, 2 = right of (2.12). -/
def maEnum (mode d n : ℕ) : ℤ :=
  if mode = 0 then maDil d n - maE2 n
  else if mode = 1 then (d:ℤ) * maDil d n - maE2 n
  else if n = 0 then (d:ℤ)-1 else maDil d n - maE2 n
def maEs (mode d : ℕ) (z : ℤ) (n : ℕ) := z * maEnum mode d n
def maLiteral (mode g n : ℕ) : ℤ :=
  match g with
  | 0 => 0
  | 1 => maEs mode 2 (5765760) n
  | 2 => (8648640) * maEta 0 [1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -2, -2] n
  | 3 => maEs mode 3 (3243240) n
  | 4 => (8648640) * maEta 0 [1, 1, 1, 1, 1, 1, -3, -3] n
  | 5 => (8648640) * maEta 0 [2, 2, 2, 2, 2, 2, 2, 2, -4, -4, -4, -4] n
  | 6 => maEs mode 4 (2882880) n + maEs mode 2 (-1441440) n
  | 7 => (8648640) * maEta 0 [1, 1, 1, 1, 2, 2, -4, -4] n
  | 8 => maEs mode 5 (1801800) n
  | 9 => maEs mode 6 (2162160) n + maEs mode 3 (-1081080) n + maEs mode 2 (-720720) n
  | 10 => (8648640) * maEta 0 [1, 1, 2, 2, 3, 3, -6, -6] n
  | 11 => maEs mode 7 (1261260) n
  | 12 => maEs mode 8 (1441440) n + maEs mode 4 (-720720) n
  | 13 => (8648640) * maEta 0 [1, 1, 1, 2, 5, -10] n
  | 14 => maEs mode 11 (792792) n + (-19027008) * maEta 1 [1, 1, 11, 11] n
  | 15 => (8648640) * maEta 0 [1, 1, 1, 4, 4, 6, 6, 6, -2, -3, -12, -12] n
  | 16 => (8648640) * maEta 0 [1, 1, 1, 1, 4, 6, -2, -12] n
  | 17 => maEs mode 14 (840840) n + maEs mode 7 (-420420) n + maEs mode 2 (-120120) n + (-20180160) * maEta 1 [1, 2, 7, 14] n
  | 18 => maEs mode 15 (675675) n + maEs mode 5 (-225225) n + maEs mode 3 (-135135) n + (-16216200) * maEta 1 [1, 3, 5, 15] n
  | 19 => (10090080) * maEta 0 [1, 1, 1, 7, 7, 7, -3, -21] n + (-1441440) * maEta 0 [1, 1, 1, 1, 1, 1, -3, -3] n
  | 20 => maEs mode 23 (376740) n + (-298378080) * maEta 2 [1, 1, 23, 23] n + (397837440) * maEta 4 [2, 2, 46, 46] n + (397837440) * maEta 3 [1, 2, 23, 46] n + (99459360) * maEta 1 [1, 1, 1, 23, 23, 23, -2, -46] n
  | _ => 0
def maF (g n : ℕ) : ℤ := if g = 20 then
  maEs 1 23 (376740) n + (-54250560) * maEta 2 [1, 1, 23, 23] n + (-36167040) * maEta 4 [2, 2, 46, 46] n + (-36167040) * maEta 3 [1, 2, 23, 46] n + (-9041760) * maEta 1 [1, 1, 1, 23, 23, 23, -2, -46] n
  else maLiteral 1 g n

def maFC (mode i : ℕ) (printed : List ℤ) : Prop :=
  (∀ n : ℕ, maF i n = maLiteral mode i n) ∧ (List.range 10).map (maF i) = printed

def maFP0 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def claim_27 : Prop := maFC 0 0 maFP0
set_option maxHeartbeats 3000000 in
theorem prove_claim_27 : claim_27 := by
  constructor
  · intro n; rfl
  · decide +kernel
def maFP1 : List ℤ := [5765760, 138378240, 138378240, 553512960, 138378240, 830269440, 553512960, 1107025920, 138378240, 1798917120]
def maSubstitutePrintedLhs28 : Prop := maFC 0 1 maFP1

theorem maSubstitutePrintedLhs28Evidence : ¬ maSubstitutePrintedLhs28 := by
  intro h
  have e := h.1 0
  revert e
  decide +kernel
set_option maxHeartbeats 3000000 in
theorem maNormF1 : (List.range 10).map (maF 1) = maFP1 := by decide +kernel
def maFP2 : List ℤ := [8648640, -69189120, 207567360, -276756480, 207567360, -415134720, 830269440, -553512960, 207567360, -899458560]
def claim_29 : Prop := maFC 0 2 maFP2
set_option maxHeartbeats 3000000 in
theorem prove_claim_29 : claim_29 := by
  constructor
  · intro n; rfl
  · decide +kernel
def maFP3 : List ℤ := [6486480, 77837760, 233513280, 77837760, 544864320, 467026560, 233513280, 622702080, 1167566400, 77837760]
def maSubstitutePrintedLhs30 : Prop := maFC 0 3 maFP3

theorem maSubstitutePrintedLhs30Evidence : ¬ maSubstitutePrintedLhs30 := by
  intro h
  have e := h.1 0
  revert e
  decide +kernel
set_option maxHeartbeats 3000000 in
theorem maNormF3 : (List.range 10).map (maF 3) = maFP3 := by decide +kernel
def maFP4 : List ℤ := [8648640, -51891840, 77837760, 103783680, -363242880, 155675520, 311351040, -415134720, 389188800, 103783680]
def claim_31 : Prop := maFC 0 4 maFP4
set_option maxHeartbeats 3000000 in
theorem prove_claim_31 : claim_31 := by
  constructor
  · intro n; rfl
  · decide +kernel
def maFP5 : List ℤ := [8648640, 0, -69189120, 0, 207567360, 0, -276756480, 0, 207567360, 0]
def claim_32 : Prop := maFC 0 5 maFP5
set_option maxHeartbeats 3000000 in
theorem prove_claim_32 : claim_32 := by
  constructor
  · intro n; rfl
  · decide +kernel
def maFP6 : List ℤ := [7207200, 34594560, 172972800, 138378240, 172972800, 207567360, 691891200, 276756480, 172972800, 449729280]
def maSubstitutePrintedLhs33 : Prop := maFC 0 6 maFP6

theorem maSubstitutePrintedLhs33Evidence : ¬ maSubstitutePrintedLhs33 := by
  intro h
  have e := h.1 0
  revert e
  decide +kernel
set_option maxHeartbeats 3000000 in
theorem maNormF6 : (List.range 10).map (maF 6) = maFP6 := by decide +kernel
def maFP7 : List ℤ := [8648640, -34594560, 0, 138378240, -69189120, -207567360, 0, 276756480, 207567360, -449729280]
def claim_34 : Prop := maFC 0 7 maFP7
set_option maxHeartbeats 3000000 in
theorem prove_claim_34 : claim_34 := by
  constructor
  · intro n; rfl
  · decide +kernel
def maFP8 : List ℤ := [7207200, 43243200, 129729600, 172972800, 302702400, 43243200, 518918400, 345945600, 648648000, 562161600]
def maSubstitutePrintedLhs35 : Prop := maFC 0 8 maFP8

theorem maSubstitutePrintedLhs35Evidence : ¬ maSubstitutePrintedLhs35 := by
  intro h
  have e := h.1 0
  revert e
  decide +kernel
set_option maxHeartbeats 3000000 in
theorem maNormF8 : (List.range 10).map (maF 8) = maFP8 := by decide +kernel
def maFP9 : List ℤ := [7927920, 8648640, 60540480, 112432320, 164324160, 51891840, 164324160, 69189120, 371891520, 423783360]
def maSubstitutePrintedLhs36 : Prop := maFC 0 9 maFP9

theorem maSubstitutePrintedLhs36Evidence : ¬ maSubstitutePrintedLhs36 := by
  intro h
  have e := h.1 0
  revert e
  decide +kernel
set_option maxHeartbeats 3000000 in
theorem maNormF9 : (List.range 10).map (maF 9) = maFP9 := by decide +kernel
def maFP10 : List ℤ := [8648640, -17297280, -25945920, 34594560, 51891840, 51891840, -103783680, -138378240, -25945920, 34594560]
def claim_37 : Prop := maFC 0 10 maFP10
set_option maxHeartbeats 3000000 in
theorem prove_claim_37 : claim_37 := by
  constructor
  · intro n; rfl
  · decide +kernel
def maFP11 : List ℤ := [7567560, 30270240, 90810720, 121080960, 211891680, 181621440, 363242880, 30270240, 454053600, 393513120]
def maSubstitutePrintedLhs38 : Prop := maFC 0 11 maFP11

theorem maSubstitutePrintedLhs38Evidence : ¬ maSubstitutePrintedLhs38 := by
  intro h
  have e := h.1 0
  revert e
  decide +kernel
set_option maxHeartbeats 3000000 in
theorem maNormF11 : (List.range 10).map (maF 11) = maFP11 := by decide +kernel
def maFP12 : List ℤ := [7927920, 17297280, 51891840, 69189120, 190270080, 103783680, 207567360, 138378240, 190270080, 224864640]
def maSubstitutePrintedLhs39 : Prop := maFC 0 12 maFP12

theorem maSubstitutePrintedLhs39Evidence : ¬ maSubstitutePrintedLhs39 := by
  intro h
  have e := h.1 0
  revert e
  decide +kernel
set_option maxHeartbeats 3000000 in
theorem maNormF12 : (List.range 10).map (maF 12) = maFP12 := by decide +kernel
def maFP13 : List ℤ := [8648640, -25945920, -8648640, 69189120, -8648640, -25945920, -34594560, -34594560, -8648640, 8648640]
def claim_40 : Prop := maFC 0 13 maFP13
set_option maxHeartbeats 3000000 in
theorem prove_claim_40 : claim_40 := by
  constructor
  · intro n; rfl
  · decide +kernel
def maFP14 : List ℤ := [7927920, 0, 95135040, 95135040, 95135040, 95135040, 190270080, 190270080, 285405120, 285405120]
def maSubstitutePrintedLhs41 : Prop := maFC 0 14 maFP14

theorem maSubstitutePrintedLhs41Evidence : ¬ maSubstitutePrintedLhs41 := by
  intro h
  have e := h.1 0
  revert e
  decide +kernel
set_option maxHeartbeats 3000000 in
theorem maNormF14 : (List.range 10).map (maF 14) = maFP14 := by decide +kernel
def maFP15 : List ℤ := [8648640, -25945920, 8648640, 25945920, -25945920, 51891840, -43243200, 0, -25945920, -25945920]
def claim_42 : Prop := maFC 0 15 maFP15
set_option maxHeartbeats 3000000 in
theorem prove_claim_42 : claim_42 := by
  constructor
  · intro n; rfl
  · decide +kernel
def maFP16 : List ℤ := [8648640, -34594560, 25945920, 34594560, -17297280, 0, -103783680, 69189120, -25945920, 69189120]
def claim_43 : Prop := maFC 0 16 maFP16
set_option maxHeartbeats 3000000 in
theorem prove_claim_43 : claim_43 := by
  constructor
  · intro n; rfl
  · decide +kernel
def maFP17 : List ℤ := [8288280, -12972960, 47567520, 69189120, 47567520, 43243200, 69189120, 108108000, 168648480, 73513440]
def maSubstitutePrintedLhs44 : Prop := maFC 0 17 maFP17

theorem maSubstitutePrintedLhs44Evidence : ¬ maSubstitutePrintedLhs44 := by
  intro h
  have e := h.1 0
  revert e
  decide +kernel
set_option maxHeartbeats 3000000 in
theorem maNormF17 : (List.range 10).map (maF 17) = maFP17 := by decide +kernel
def maFP18 : List ℤ := [8288280, -8648640, 38918880, 56216160, 69189120, 56216160, 103783680, 60540480, 64864800, 121080960]
def maSubstitutePrintedLhs45 : Prop := maFC 0 18 maFP18

theorem maSubstitutePrintedLhs45Evidence : ¬ maSubstitutePrintedLhs45 := by
  intro h
  have e := h.1 0
  revert e
  decide +kernel
set_option maxHeartbeats 3000000 in
theorem maNormF18 : (List.range 10).map (maF 18) = maFP18 := by decide +kernel
def maFP19 : List ℤ := [8648640, -21621600, -12972960, 43243200, 30270240, -25945920, -51891840, -21621600, 25945920, 43243200]
def claim_46 : Prop := maFC 0 19 maFP19
set_option maxHeartbeats 3000000 in
theorem prove_claim_46 : claim_46 := by
  constructor
  · intro n; rfl
  · decide +kernel
def maFP20 : List ℤ := [8288280, 0, 0, 99459360, 99459360, 0, 99459360, 0, 198918720, 99459360]
def maSubstitutePrintedLhs47 : Prop := maFC 0 20 maFP20

theorem maSubstitutePrintedLhs47Evidence : ¬ maSubstitutePrintedLhs47 := by
  intro h
  have e := h.1 0
  revert e
  decide +kernel
set_option maxHeartbeats 3000000 in
theorem maNormF20 : (List.range 10).map (maF 20) = maFP20 := by decide +kernel
theorem ma23DifferentEvenWithNormalization : maLiteral 1 20 1 ≠ maF 20 1 := by decide +kernel
def maLiteralCongruence48 : Prop := ∀ i : ℕ, (24 : ℤ) ∣ (maEnum 0 2 i - if i = 0 then 1 else 0)

def maLiteralCongruence49 : Prop := ∀ i : ℕ, (12 : ℤ)*2 ∣ (maEnum 0 3 i - if i = 0 then 2 else 0)

theorem maLiteralCongruence48Evidence : ¬ maLiteralCongruence48 := by
  intro h
  have e := h 0
  revert e
  decide +kernel
theorem maLiteralCongruence49Evidence : ¬ maLiteralCongruence49 := by
  intro h
  have e := h 0
  revert e
  decide +kernel
def maFtwo (k : ℕ) : ℤ :=
  ((List.range (2*k+1)).map fun j =>
    ((List.range j).map fun m => if 0 < m ∧ j%2 ≠ m%2 ∧ j*m = 2*k then
       (-1:ℤ)^j * (m:ℤ) else 0).sum).sum
def maBase (k : ℕ) : ℤ := 48*maFtwo k - 2*maE2 k
def claim_50 : Prop := ∀ k : ℕ, (48:ℤ) ∣ (maBase k + if k = 0 then 2 else 0)
theorem prove_claim_50 : claim_50 := by
  intro k
  by_cases h : k = 0
  · subst k; decide +kernel
  · simp only [maBase,maE2,if_neg h]
    exact ⟨maFtwo k + maSig k, by ring⟩



/- Each maRestriction theorem above checks one column of the
restriction matrix against the full character tables. Coordinates of
a virtual M24 character are its integral multiplicities in Table 1 order.
Virtual Co0 characters on the first 32 irreducibles are indexed in order
1, sigma1..sigma19, spin1..spin12. The row formulas below reproduce
exactly those 32 columns. -/
abbrev maVC := Fin 26 → ℤ
abbrev maVS := Fin 32 → ℤ
def maRestriction (a : maVS) (v : maVC) : Prop :=
  v 0 = a 0 + a 2 + (3) * a 5 + a 8 + (4) * a 9 + (3) * a 13 + (2) * a 15 + a 20 + (2) * a 22 + (4) * a 25 + (2) * a 28 + a 29 ∧
  v 1 = a 1 + (2) * a 2 + (5) * a 5 + a 6 + (4) * a 8 + (6) * a 9 + (9) * a 13 + (2) * a 15 + a 16 + a 17 + a 20 + (3) * a 22 + (2) * a 23 + (9) * a 25 + (8) * a 28 + (4) * a 29 + a 30 ∧
  v 2 = a 11 + a 31 ∧
  v 3 = a 11 + a 31 ∧
  v 4 = (3) * a 16 + (3) * a 17 + a 18 + a 19 + a 29 ∧
  v 5 = (3) * a 16 + (3) * a 17 + a 18 + a 19 + a 29 ∧
  v 6 = a 2 + (5) * a 5 + (3) * a 6 + a 7 + (4) * a 8 + (9) * a 9 + a 11 + (13) * a 13 + (9) * a 15 + (2) * a 16 + (2) * a 17 + (3) * a 18 + (2) * a 19 + (2) * a 22 + (2) * a 23 + (10) * a 25 + (2) * a 27 + (12) * a 28 + (8) * a 29 + (2) * a 30 ∧
  v 7 = a 1 + (2) * a 5 + a 6 + (2) * a 7 + (5) * a 8 + (2) * a 9 + (9) * a 13 + a 14 + (3) * a 15 + a 16 + a 17 + a 19 + a 21 + a 22 + (2) * a 23 + (5) * a 25 + a 27 + (10) * a 28 + (5) * a 29 + (5) * a 30 ∧
  v 8 = (3) * a 5 + a 6 + (2) * a 8 + (7) * a 9 + (3) * a 11 + a 12 + (10) * a 13 + (10) * a 15 + (5) * a 16 + (5) * a 17 + (4) * a 18 + (2) * a 19 + a 22 + (7) * a 25 + (2) * a 27 + (8) * a 28 + (7) * a 29 + a 30 + (2) * a 31 ∧
  v 9 = a 4 + (2) * a 12 + (4) * a 14 + a 15 + (2) * a 16 + a 17 + a 18 + (3) * a 19 + a 24 + (2) * a 26 + (2) * a 30 + (2) * a 31 ∧
  v 10 = a 4 + (2) * a 12 + (4) * a 14 + a 15 + a 16 + (2) * a 17 + a 18 + (3) * a 19 + a 24 + (2) * a 26 + (2) * a 30 + (2) * a 31 ∧
  v 11 = a 10 + a 11 + a 12 + (2) * a 14 + a 15 + a 16 + a 17 + (2) * a 18 + (2) * a 19 + a 26 + a 27 + a 30 + (5) * a 31 ∧
  v 12 = a 10 + a 11 + a 12 + (2) * a 14 + a 15 + a 16 + a 17 + (2) * a 18 + (2) * a 19 + a 26 + a 27 + a 30 + (5) * a 31 ∧
  v 13 = a 5 + a 6 + (3) * a 9 + (3) * a 11 + a 12 + (6) * a 13 + (2) * a 14 + (10) * a 15 + (3) * a 16 + (3) * a 17 + (8) * a 18 + (8) * a 19 + (2) * a 25 + (2) * a 27 + (4) * a 28 + (4) * a 29 + (2) * a 30 + (2) * a 31 ∧
  v 14 = a 11 + (2) * a 12 + (2) * a 14 + a 16 + a 17 + (2) * a 18 + (2) * a 19 + a 26 + a 27 + a 30 + (5) * a 31 ∧
  v 15 = a 11 + (2) * a 12 + (2) * a 14 + a 16 + a 17 + (2) * a 18 + (2) * a 19 + a 26 + a 27 + a 30 + (5) * a 31 ∧
  v 16 = (2) * a 5 + a 6 + (3) * a 8 + (5) * a 9 + (2) * a 10 + (2) * a 11 + a 12 + (14) * a 13 + a 14 + (10) * a 15 + (8) * a 16 + (8) * a 17 + (9) * a 18 + (6) * a 19 + a 22 + (7) * a 25 + (4) * a 27 + (10) * a 28 + (9) * a 29 + (3) * a 30 + (2) * a 31 ∧
  v 17 = a 3 + a 4 + (2) * a 7 + a 8 + a 10 + a 11 + (3) * a 12 + (3) * a 13 + (9) * a 14 + (6) * a 15 + (2) * a 16 + (2) * a 17 + (3) * a 18 + (8) * a 19 + a 21 + (2) * a 24 + (4) * a 26 + a 27 + (4) * a 28 + (2) * a 29 + (8) * a 30 + (6) * a 31 ∧
  v 18 = a 6 + a 9 + a 10 + (4) * a 11 + (2) * a 12 + (4) * a 13 + (4) * a 14 + (9) * a 15 + (4) * a 16 + (4) * a 17 + (9) * a 18 + (9) * a 19 + a 26 + (3) * a 27 + (3) * a 28 + (3) * a 29 + (3) * a 30 + (7) * a 31 ∧
  v 19 = a 8 + a 9 + a 10 + (3) * a 11 + (3) * a 12 + (7) * a 13 + (3) * a 14 + (8) * a 15 + (8) * a 16 + (8) * a 17 + (9) * a 18 + (8) * a 19 + (2) * a 25 + a 26 + (3) * a 27 + (5) * a 28 + (5) * a 29 + (3) * a 30 + (9) * a 31 ∧
  v 20 = a 5 + a 6 + a 8 + (4) * a 9 + a 10 + (6) * a 11 + (4) * a 12 + (11) * a 13 + (5) * a 14 + (16) * a 15 + (13) * a 16 + (13) * a 17 + (15) * a 18 + (14) * a 19 + (4) * a 25 + a 26 + (5) * a 27 + (9) * a 28 + (9) * a 29 + (5) * a 30 + (9) * a 31 ∧
  v 21 = (2) * a 5 + (2) * a 6 + (2) * a 7 + (4) * a 8 + (6) * a 9 + (2) * a 10 + (5) * a 11 + (4) * a 12 + (18) * a 13 + (6) * a 14 + (19) * a 15 + (14) * a 16 + (14) * a 17 + (15) * a 18 + (15) * a 19 + a 23 + a 24 + (8) * a 25 + a 26 + (7) * a 27 + (17) * a 28 + (14) * a 29 + (10) * a 30 + (7) * a 31 ∧
  v 22 = a 6 + a 8 + (3) * a 9 + (2) * a 10 + (7) * a 11 + (5) * a 12 + (10) * a 13 + (7) * a 14 + (19) * a 15 + (19) * a 16 + (19) * a 17 + (24) * a 18 + (23) * a 19 + (2) * a 25 + a 26 + (7) * a 27 + (7) * a 28 + (11) * a 29 + (7) * a 30 + (13) * a 31 ∧
  v 23 = a 4 + a 7 + a 10 + (7) * a 11 + (11) * a 12 + (3) * a 13 + (15) * a 14 + (9) * a 15 + (10) * a 16 + (10) * a 17 + (14) * a 18 + (18) * a 19 + (2) * a 24 + (7) * a 26 + (5) * a 27 + (3) * a 28 + (3) * a 29 + (9) * a 30 + (21) * a 31 ∧
  v 24 = a 6 + a 10 + (10) * a 11 + (8) * a 12 + (5) * a 13 + (10) * a 14 + (11) * a 15 + (12) * a 16 + (12) * a 17 + (20) * a 18 + (20) * a 19 + (3) * a 26 + (7) * a 27 + (3) * a 28 + (5) * a 29 + (7) * a 30 + (21) * a 31 ∧
  v 25 = (2) * a 7 + a 8 + a 9 + (5) * a 10 + (11) * a 11 + (15) * a 12 + (11) * a 13 + (21) * a 14 + (22) * a 15 + (29) * a 16 + (29) * a 17 + (31) * a 18 + (34) * a 19 + (2) * a 24 + (2) * a 25 + (8) * a 26 + (12) * a 27 + (10) * a 28 + (12) * a 29 + (16) * a 30 + (34) * a 31
def maAdmissible (v : maVC) : Prop :=
  v 2 = v 3 ∧ v 4 = v 5 ∧ v 11 = v 12 ∧ v 14 = v 15 ∧
  (2:ℤ) ∣ (v 20 - v 13 - v 19)
def claim_93 : Prop := ∀ v : maVC, (∃ a : maVS, maRestriction a v) ↔ maAdmissible v
set_option maxHeartbeats 2000000 in
theorem maNecessary (v : maVC) (a : maVS) (ha : maRestriction a v) : maAdmissible v := by
  rcases ha with ⟨_, _, h2, h3, h4, h5, _, _, _, _, _, h11, h12, h13, h14, h15, _, _, _, h19, h20, _, _, _, _, _⟩
  refine ⟨h2.trans h3.symm, h4.trans h5.symm, h11.trans h12.symm, h14.trans h15.symm, ?_⟩
  refine ⟨(-1) * a 13 + (-1) * a 15 + a 16 + a 17 + (-1) * a 18 + (-1) * a 19 + (-1) * a 31, ?_⟩
  omega
def maLift (v : maVC) (q : ℤ) : maVS := fun i => match i.val with
  | 0 => v 0 + (-1) * v 1 + (-2) * v 2 + v 4 + (-2) * v 8 + (3) * v 9 + (3) * v 10 + (4) * v 11 + (2) * v 13 + (-6) * v 14 + (2) * v 16 + (2) * v 19 + (6) * q + (-1) * v 21 + (-6) * v 22 + (5) * v 23 + (4) * v 24 + (4) * v 25
  | 1 => v 2 + v 4 + (-1) * v 6 + (-4) * v 8 + (5) * v 11 + (5) * v 13 + (-3) * v 14 + (4) * v 16 + (3) * v 19 + (-7) * v 22 + (6) * v 23 + (2) * v 24 + (-1) * v 25
  | 2 => (-11) * v 2 + (3) * v 4 + v 6 + (6) * v 8 + (12) * v 9 + (12) * v 10 + (-3) * v 11 + (-7) * v 13 + (-5) * v 14 + (-7) * v 16 + (4) * v 18 + (-6) * v 19 + (12) * q + (-1) * v 21 + (-3) * v 23 + (2) * v 24 + (13) * v 25
  | 3 => (-4) * v 2 + (2) * v 4 + (-1) * v 6 + (-1) * v 7 + (8) * v 8 + (4) * v 9 + (4) * v 10 + (-7) * v 11 + (-8) * v 13 + (4) * v 14 + (-7) * v 16 + v 17 + (2) * v 18 + (-5) * v 19 + (2) * q + v 21 + (9) * v 22 + (-8) * v 23 + (-3) * v 24 + (3) * v 25
  | 4 => (8) * v 2 + (-4) * v 4 + (2) * v 8 + (-7) * v 9 + (-7) * v 10 + (-8) * v 11 + (-2) * v 13 + (10) * v 14 + (-3) * v 16 + (-3) * v 18 + (-9) * q + v 21 + (9) * v 22 + (-10) * v 23 + (-5) * v 24 + (-8) * v 25
  | 5 => (6) * v 2 + (-3) * v 4 + (8) * v 8 + (-7) * v 9 + (-7) * v 10 + (-16) * v 11 + (-9) * v 13 + (14) * v 14 + (-8) * v 16 + (-2) * v 18 + (-3) * v 19 + (-13) * q + (16) * v 22 + (-19) * v 23 + (-7) * v 24 + (-7) * v 25
  | 6 => (-7) * v 2 + (4) * v 4 + (-5) * v 8 + (7) * v 9 + (7) * v 10 + (10) * v 11 + (4) * v 13 + (-11) * v 14 + (4) * v 16 + (2) * v 18 + (2) * v 19 + (8) * q + (-11) * v 22 + (11) * v 23 + (5) * v 24 + (6) * v 25
  | 7 => (-3) * v 2 + (2) * v 4 + (2) * v 9 + (2) * v 10 + (3) * v 11 + v 13 + (-3) * v 14 + v 18 + (-1) * v 19 + (2) * q + v 21 + (-2) * v 22 + (3) * v 23 + (2) * v 25
  | 8 => (-7) * v 2 + (3) * v 4 + (6) * v 8 + (7) * v 9 + (7) * v 10 + (-2) * v 11 + (-7) * v 13 + (-1) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (4) * q + (4) * v 22 + (-3) * v 23 + (-1) * v 24 + (6) * v 25
  | 9 => (-3) * v 2 + (2) * v 4 + (5) * v 8 + (7) * v 9 + (7) * v 10 + (-4) * v 11 + (-5) * v 13 + (2) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (5) * q + (4) * v 22 + (-4) * v 23 + (-2) * v 24 + (6) * v 25
  | 10 => (2) * v 2 + (-1) * v 4 + v 8 + (-3) * v 11 + (-2) * v 13 + (2) * v 14 + (-2) * v 16 + (-1) * v 18 + (-1) * v 19 + (3) * v 22 + (-4) * v 23 + (-1) * v 24 + v 25
  | 11 => (-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25
  | 12 => (-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25
  | 13 => (-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25
  | 14 => (2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25
  | 15 => (-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25
  | 16 => (-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25
  | 17 => (-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25
  | 18 => (-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25
  | 19 => (7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25
  | 20 => v 1 + (-11) * v 2 + (7) * v 4 + (-1) * v 6 + (7) * v 8 + (9) * v 9 + (9) * v 10 + (-1) * v 11 + (-6) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (8) * q + (2) * v 21 + (4) * v 22 + (-2) * v 23 + (-1) * v 24 + (8) * v 25
  | 21 => (5) * v 2 + (-2) * v 4 + v 6 + v 7 + (-6) * v 8 + (-3) * v 9 + (-3) * v 10 + (4) * v 11 + (7) * v 13 + (-3) * v 14 + (5) * v 16 + (-3) * v 18 + (6) * v 19 + q + (-2) * v 21 + (-7) * v 22 + (5) * v 23 + (3) * v 24 + (-3) * v 25
  | 22 => (13) * v 2 + (-6) * v 4 + (-13) * v 8 + (-14) * v 9 + (-14) * v 10 + (8) * v 11 + (13) * v 13 + (13) * v 16 + (-5) * v 18 + (10) * v 19 + (-10) * q + (-9) * v 22 + (11) * v 23 + (2) * v 24 + (-13) * v 25
  | 23 => (-12) * v 2 + (4) * v 4 + (13) * v 8 + (14) * v 9 + (14) * v 10 + (-10) * v 11 + (-12) * v 13 + (-1) * v 14 + (-13) * v 16 + (4) * v 18 + (-11) * v 19 + (13) * q + (9) * v 22 + (-10) * v 23 + (-1) * v 24 + (15) * v 25
  | 24 => (14) * v 2 + (-4) * v 4 + (-8) * v 8 + (-11) * v 9 + (-11) * v 10 + (3) * v 11 + (8) * v 13 + (2) * v 14 + (9) * v 16 + (-3) * v 18 + (10) * v 19 + (-14) * q + (-1) * v 21 + (-5) * v 22 + (5) * v 23 + (-1) * v 24 + (-14) * v 25
  | 25 => (-1) * v 2 + (-10) * v 8 + (-2) * v 9 + (-2) * v 10 + (15) * v 11 + (11) * v 13 + (-11) * v 14 + (10) * v 16 + (-2) * v 18 + (7) * v 19 + (3) * q + (-14) * v 22 + (16) * v 23 + (6) * v 24 + (-2) * v 25
  | 26 => (-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25
  | 27 => (3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25
  | 28 => (16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25
  | 29 => (6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25
  | 30 => (-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25
  | 31 => (3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25
  | _ => 0
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem maSufficient (v : maVC) (q : ℤ) (h0 : v 2 = v 3) (h1 : v 4 = v 5)
    (h2 : v 11 = v 12) (h3 : v 14 = v 15) (h4 : v 20 - v 13 - v 19 = 2 * q) :
    maRestriction (maLift v q) v := by
  refine ⟨?_, ?_⟩
  · change v 0 = (v 0 + (-1) * v 1 + (-2) * v 2 + v 4 + (-2) * v 8 + (3) * v 9 + (3) * v 10 + (4) * v 11 + (2) * v 13 + (-6) * v 14 + (2) * v 16 + (2) * v 19 + (6) * q + (-1) * v 21 + (-6) * v 22 + (5) * v 23 + (4) * v 24 + (4) * v 25) + ((-11) * v 2 + (3) * v 4 + v 6 + (6) * v 8 + (12) * v 9 + (12) * v 10 + (-3) * v 11 + (-7) * v 13 + (-5) * v 14 + (-7) * v 16 + (4) * v 18 + (-6) * v 19 + (12) * q + (-1) * v 21 + (-3) * v 23 + (2) * v 24 + (13) * v 25) + (3) * ((6) * v 2 + (-3) * v 4 + (8) * v 8 + (-7) * v 9 + (-7) * v 10 + (-16) * v 11 + (-9) * v 13 + (14) * v 14 + (-8) * v 16 + (-2) * v 18 + (-3) * v 19 + (-13) * q + (16) * v 22 + (-19) * v 23 + (-7) * v 24 + (-7) * v 25) + ((-7) * v 2 + (3) * v 4 + (6) * v 8 + (7) * v 9 + (7) * v 10 + (-2) * v 11 + (-7) * v 13 + (-1) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (4) * q + (4) * v 22 + (-3) * v 23 + (-1) * v 24 + (6) * v 25) + (4) * ((-3) * v 2 + (2) * v 4 + (5) * v 8 + (7) * v 9 + (7) * v 10 + (-4) * v 11 + (-5) * v 13 + (2) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (5) * q + (4) * v 22 + (-4) * v 23 + (-2) * v 24 + (6) * v 25) + (3) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + (2) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (v 1 + (-11) * v 2 + (7) * v 4 + (-1) * v 6 + (7) * v 8 + (9) * v 9 + (9) * v 10 + (-1) * v 11 + (-6) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (8) * q + (2) * v 21 + (4) * v 22 + (-2) * v 23 + (-1) * v 24 + (8) * v 25) + (2) * ((13) * v 2 + (-6) * v 4 + (-13) * v 8 + (-14) * v 9 + (-14) * v 10 + (8) * v 11 + (13) * v 13 + (13) * v 16 + (-5) * v 18 + (10) * v 19 + (-10) * q + (-9) * v 22 + (11) * v 23 + (2) * v 24 + (-13) * v 25) + (4) * ((-1) * v 2 + (-10) * v 8 + (-2) * v 9 + (-2) * v 10 + (15) * v 11 + (11) * v 13 + (-11) * v 14 + (10) * v 16 + (-2) * v 18 + (7) * v 19 + (3) * q + (-14) * v 22 + (16) * v 23 + (6) * v 24 + (-2) * v 25) + (2) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 1 = (v 2 + v 4 + (-1) * v 6 + (-4) * v 8 + (5) * v 11 + (5) * v 13 + (-3) * v 14 + (4) * v 16 + (3) * v 19 + (-7) * v 22 + (6) * v 23 + (2) * v 24 + (-1) * v 25) + (2) * ((-11) * v 2 + (3) * v 4 + v 6 + (6) * v 8 + (12) * v 9 + (12) * v 10 + (-3) * v 11 + (-7) * v 13 + (-5) * v 14 + (-7) * v 16 + (4) * v 18 + (-6) * v 19 + (12) * q + (-1) * v 21 + (-3) * v 23 + (2) * v 24 + (13) * v 25) + (5) * ((6) * v 2 + (-3) * v 4 + (8) * v 8 + (-7) * v 9 + (-7) * v 10 + (-16) * v 11 + (-9) * v 13 + (14) * v 14 + (-8) * v 16 + (-2) * v 18 + (-3) * v 19 + (-13) * q + (16) * v 22 + (-19) * v 23 + (-7) * v 24 + (-7) * v 25) + ((-7) * v 2 + (4) * v 4 + (-5) * v 8 + (7) * v 9 + (7) * v 10 + (10) * v 11 + (4) * v 13 + (-11) * v 14 + (4) * v 16 + (2) * v 18 + (2) * v 19 + (8) * q + (-11) * v 22 + (11) * v 23 + (5) * v 24 + (6) * v 25) + (4) * ((-7) * v 2 + (3) * v 4 + (6) * v 8 + (7) * v 9 + (7) * v 10 + (-2) * v 11 + (-7) * v 13 + (-1) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (4) * q + (4) * v 22 + (-3) * v 23 + (-1) * v 24 + (6) * v 25) + (6) * ((-3) * v 2 + (2) * v 4 + (5) * v 8 + (7) * v 9 + (7) * v 10 + (-4) * v 11 + (-5) * v 13 + (2) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (5) * q + (4) * v 22 + (-4) * v 23 + (-2) * v 24 + (6) * v 25) + (9) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + (2) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (v 1 + (-11) * v 2 + (7) * v 4 + (-1) * v 6 + (7) * v 8 + (9) * v 9 + (9) * v 10 + (-1) * v 11 + (-6) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (8) * q + (2) * v 21 + (4) * v 22 + (-2) * v 23 + (-1) * v 24 + (8) * v 25) + (3) * ((13) * v 2 + (-6) * v 4 + (-13) * v 8 + (-14) * v 9 + (-14) * v 10 + (8) * v 11 + (13) * v 13 + (13) * v 16 + (-5) * v 18 + (10) * v 19 + (-10) * q + (-9) * v 22 + (11) * v 23 + (2) * v 24 + (-13) * v 25) + (2) * ((-12) * v 2 + (4) * v 4 + (13) * v 8 + (14) * v 9 + (14) * v 10 + (-10) * v 11 + (-12) * v 13 + (-1) * v 14 + (-13) * v 16 + (4) * v 18 + (-11) * v 19 + (13) * q + (9) * v 22 + (-10) * v 23 + (-1) * v 24 + (15) * v 25) + (9) * ((-1) * v 2 + (-10) * v 8 + (-2) * v 9 + (-2) * v 10 + (15) * v 11 + (11) * v 13 + (-11) * v 14 + (10) * v 16 + (-2) * v 18 + (7) * v 19 + (3) * q + (-14) * v 22 + (16) * v 23 + (6) * v 24 + (-2) * v 25) + (8) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (4) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 2 = ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 3 = ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 4 = (3) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (3) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 5 = (3) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (3) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 6 = ((-11) * v 2 + (3) * v 4 + v 6 + (6) * v 8 + (12) * v 9 + (12) * v 10 + (-3) * v 11 + (-7) * v 13 + (-5) * v 14 + (-7) * v 16 + (4) * v 18 + (-6) * v 19 + (12) * q + (-1) * v 21 + (-3) * v 23 + (2) * v 24 + (13) * v 25) + (5) * ((6) * v 2 + (-3) * v 4 + (8) * v 8 + (-7) * v 9 + (-7) * v 10 + (-16) * v 11 + (-9) * v 13 + (14) * v 14 + (-8) * v 16 + (-2) * v 18 + (-3) * v 19 + (-13) * q + (16) * v 22 + (-19) * v 23 + (-7) * v 24 + (-7) * v 25) + (3) * ((-7) * v 2 + (4) * v 4 + (-5) * v 8 + (7) * v 9 + (7) * v 10 + (10) * v 11 + (4) * v 13 + (-11) * v 14 + (4) * v 16 + (2) * v 18 + (2) * v 19 + (8) * q + (-11) * v 22 + (11) * v 23 + (5) * v 24 + (6) * v 25) + ((-3) * v 2 + (2) * v 4 + (2) * v 9 + (2) * v 10 + (3) * v 11 + v 13 + (-3) * v 14 + v 18 + (-1) * v 19 + (2) * q + v 21 + (-2) * v 22 + (3) * v 23 + (2) * v 25) + (4) * ((-7) * v 2 + (3) * v 4 + (6) * v 8 + (7) * v 9 + (7) * v 10 + (-2) * v 11 + (-7) * v 13 + (-1) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (4) * q + (4) * v 22 + (-3) * v 23 + (-1) * v 24 + (6) * v 25) + (9) * ((-3) * v 2 + (2) * v 4 + (5) * v 8 + (7) * v 9 + (7) * v 10 + (-4) * v 11 + (-5) * v 13 + (2) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (5) * q + (4) * v 22 + (-4) * v 23 + (-2) * v 24 + (6) * v 25) + ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + (13) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + (9) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (2) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (2) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (3) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (2) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + (2) * ((13) * v 2 + (-6) * v 4 + (-13) * v 8 + (-14) * v 9 + (-14) * v 10 + (8) * v 11 + (13) * v 13 + (13) * v 16 + (-5) * v 18 + (10) * v 19 + (-10) * q + (-9) * v 22 + (11) * v 23 + (2) * v 24 + (-13) * v 25) + (2) * ((-12) * v 2 + (4) * v 4 + (13) * v 8 + (14) * v 9 + (14) * v 10 + (-10) * v 11 + (-12) * v 13 + (-1) * v 14 + (-13) * v 16 + (4) * v 18 + (-11) * v 19 + (13) * q + (9) * v 22 + (-10) * v 23 + (-1) * v 24 + (15) * v 25) + (10) * ((-1) * v 2 + (-10) * v 8 + (-2) * v 9 + (-2) * v 10 + (15) * v 11 + (11) * v 13 + (-11) * v 14 + (10) * v 16 + (-2) * v 18 + (7) * v 19 + (3) * q + (-14) * v 22 + (16) * v 23 + (6) * v 24 + (-2) * v 25) + (2) * ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + (12) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (8) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + (2) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 7 = (v 2 + v 4 + (-1) * v 6 + (-4) * v 8 + (5) * v 11 + (5) * v 13 + (-3) * v 14 + (4) * v 16 + (3) * v 19 + (-7) * v 22 + (6) * v 23 + (2) * v 24 + (-1) * v 25) + (2) * ((6) * v 2 + (-3) * v 4 + (8) * v 8 + (-7) * v 9 + (-7) * v 10 + (-16) * v 11 + (-9) * v 13 + (14) * v 14 + (-8) * v 16 + (-2) * v 18 + (-3) * v 19 + (-13) * q + (16) * v 22 + (-19) * v 23 + (-7) * v 24 + (-7) * v 25) + ((-7) * v 2 + (4) * v 4 + (-5) * v 8 + (7) * v 9 + (7) * v 10 + (10) * v 11 + (4) * v 13 + (-11) * v 14 + (4) * v 16 + (2) * v 18 + (2) * v 19 + (8) * q + (-11) * v 22 + (11) * v 23 + (5) * v 24 + (6) * v 25) + (2) * ((-3) * v 2 + (2) * v 4 + (2) * v 9 + (2) * v 10 + (3) * v 11 + v 13 + (-3) * v 14 + v 18 + (-1) * v 19 + (2) * q + v 21 + (-2) * v 22 + (3) * v 23 + (2) * v 25) + (5) * ((-7) * v 2 + (3) * v 4 + (6) * v 8 + (7) * v 9 + (7) * v 10 + (-2) * v 11 + (-7) * v 13 + (-1) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (4) * q + (4) * v 22 + (-3) * v 23 + (-1) * v 24 + (6) * v 25) + (2) * ((-3) * v 2 + (2) * v 4 + (5) * v 8 + (7) * v 9 + (7) * v 10 + (-4) * v 11 + (-5) * v 13 + (2) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (5) * q + (4) * v 22 + (-4) * v 23 + (-2) * v 24 + (6) * v 25) + (9) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + (3) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + ((5) * v 2 + (-2) * v 4 + v 6 + v 7 + (-6) * v 8 + (-3) * v 9 + (-3) * v 10 + (4) * v 11 + (7) * v 13 + (-3) * v 14 + (5) * v 16 + (-3) * v 18 + (6) * v 19 + q + (-2) * v 21 + (-7) * v 22 + (5) * v 23 + (3) * v 24 + (-3) * v 25) + ((13) * v 2 + (-6) * v 4 + (-13) * v 8 + (-14) * v 9 + (-14) * v 10 + (8) * v 11 + (13) * v 13 + (13) * v 16 + (-5) * v 18 + (10) * v 19 + (-10) * q + (-9) * v 22 + (11) * v 23 + (2) * v 24 + (-13) * v 25) + (2) * ((-12) * v 2 + (4) * v 4 + (13) * v 8 + (14) * v 9 + (14) * v 10 + (-10) * v 11 + (-12) * v 13 + (-1) * v 14 + (-13) * v 16 + (4) * v 18 + (-11) * v 19 + (13) * q + (9) * v 22 + (-10) * v 23 + (-1) * v 24 + (15) * v 25) + (5) * ((-1) * v 2 + (-10) * v 8 + (-2) * v 9 + (-2) * v 10 + (15) * v 11 + (11) * v 13 + (-11) * v 14 + (10) * v 16 + (-2) * v 18 + (7) * v 19 + (3) * q + (-14) * v 22 + (16) * v 23 + (6) * v 24 + (-2) * v 25) + ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + (10) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (5) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + (5) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 8 = (3) * ((6) * v 2 + (-3) * v 4 + (8) * v 8 + (-7) * v 9 + (-7) * v 10 + (-16) * v 11 + (-9) * v 13 + (14) * v 14 + (-8) * v 16 + (-2) * v 18 + (-3) * v 19 + (-13) * q + (16) * v 22 + (-19) * v 23 + (-7) * v 24 + (-7) * v 25) + ((-7) * v 2 + (4) * v 4 + (-5) * v 8 + (7) * v 9 + (7) * v 10 + (10) * v 11 + (4) * v 13 + (-11) * v 14 + (4) * v 16 + (2) * v 18 + (2) * v 19 + (8) * q + (-11) * v 22 + (11) * v 23 + (5) * v 24 + (6) * v 25) + (2) * ((-7) * v 2 + (3) * v 4 + (6) * v 8 + (7) * v 9 + (7) * v 10 + (-2) * v 11 + (-7) * v 13 + (-1) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (4) * q + (4) * v 22 + (-3) * v 23 + (-1) * v 24 + (6) * v 25) + (7) * ((-3) * v 2 + (2) * v 4 + (5) * v 8 + (7) * v 9 + (7) * v 10 + (-4) * v 11 + (-5) * v 13 + (2) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (5) * q + (4) * v 22 + (-4) * v 23 + (-2) * v 24 + (6) * v 25) + (3) * ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (10) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + (10) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (5) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (5) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (4) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (2) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + ((13) * v 2 + (-6) * v 4 + (-13) * v 8 + (-14) * v 9 + (-14) * v 10 + (8) * v 11 + (13) * v 13 + (13) * v 16 + (-5) * v 18 + (10) * v 19 + (-10) * q + (-9) * v 22 + (11) * v 23 + (2) * v 24 + (-13) * v 25) + (7) * ((-1) * v 2 + (-10) * v 8 + (-2) * v 9 + (-2) * v 10 + (15) * v 11 + (11) * v 13 + (-11) * v 14 + (10) * v 16 + (-2) * v 18 + (7) * v 19 + (3) * q + (-14) * v 22 + (16) * v 23 + (6) * v 24 + (-2) * v 25) + (2) * ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + (8) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (7) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (2) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 9 = ((8) * v 2 + (-4) * v 4 + (2) * v 8 + (-7) * v 9 + (-7) * v 10 + (-8) * v 11 + (-2) * v 13 + (10) * v 14 + (-3) * v 16 + (-3) * v 18 + (-9) * q + v 21 + (9) * v 22 + (-10) * v 23 + (-5) * v 24 + (-8) * v 25) + (2) * ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (4) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (2) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (3) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + ((14) * v 2 + (-4) * v 4 + (-8) * v 8 + (-11) * v 9 + (-11) * v 10 + (3) * v 11 + (8) * v 13 + (2) * v 14 + (9) * v 16 + (-3) * v 18 + (10) * v 19 + (-14) * q + (-1) * v 21 + (-5) * v 22 + (5) * v 23 + (-1) * v 24 + (-14) * v 25) + (2) * ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + (2) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (2) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 10 = ((8) * v 2 + (-4) * v 4 + (2) * v 8 + (-7) * v 9 + (-7) * v 10 + (-8) * v 11 + (-2) * v 13 + (10) * v 14 + (-3) * v 16 + (-3) * v 18 + (-9) * q + v 21 + (9) * v 22 + (-10) * v 23 + (-5) * v 24 + (-8) * v 25) + (2) * ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (4) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (2) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (3) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + ((14) * v 2 + (-4) * v 4 + (-8) * v 8 + (-11) * v 9 + (-11) * v 10 + (3) * v 11 + (8) * v 13 + (2) * v 14 + (9) * v 16 + (-3) * v 18 + (10) * v 19 + (-14) * q + (-1) * v 21 + (-5) * v 22 + (5) * v 23 + (-1) * v 24 + (-14) * v 25) + (2) * ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + (2) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (2) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 11 = ((2) * v 2 + (-1) * v 4 + v 8 + (-3) * v 11 + (-2) * v 13 + (2) * v 14 + (-2) * v 16 + (-1) * v 18 + (-1) * v 19 + (3) * v 22 + (-4) * v 23 + (-1) * v 24 + v 25) + ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (2) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (2) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (2) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (5) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 12 = ((2) * v 2 + (-1) * v 4 + v 8 + (-3) * v 11 + (-2) * v 13 + (2) * v 14 + (-2) * v 16 + (-1) * v 18 + (-1) * v 19 + (3) * v 22 + (-4) * v 23 + (-1) * v 24 + v 25) + ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (2) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (2) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (2) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (5) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 13 = ((6) * v 2 + (-3) * v 4 + (8) * v 8 + (-7) * v 9 + (-7) * v 10 + (-16) * v 11 + (-9) * v 13 + (14) * v 14 + (-8) * v 16 + (-2) * v 18 + (-3) * v 19 + (-13) * q + (16) * v 22 + (-19) * v 23 + (-7) * v 24 + (-7) * v 25) + ((-7) * v 2 + (4) * v 4 + (-5) * v 8 + (7) * v 9 + (7) * v 10 + (10) * v 11 + (4) * v 13 + (-11) * v 14 + (4) * v 16 + (2) * v 18 + (2) * v 19 + (8) * q + (-11) * v 22 + (11) * v 23 + (5) * v 24 + (6) * v 25) + (3) * ((-3) * v 2 + (2) * v 4 + (5) * v 8 + (7) * v 9 + (7) * v 10 + (-4) * v 11 + (-5) * v 13 + (2) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (5) * q + (4) * v 22 + (-4) * v 23 + (-2) * v 24 + (6) * v 25) + (3) * ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (6) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + (2) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + (10) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (3) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (3) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (8) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (8) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + (2) * ((-1) * v 2 + (-10) * v 8 + (-2) * v 9 + (-2) * v 10 + (15) * v 11 + (11) * v 13 + (-11) * v 14 + (10) * v 16 + (-2) * v 18 + (7) * v 19 + (3) * q + (-14) * v 22 + (16) * v 23 + (6) * v 24 + (-2) * v 25) + (2) * ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + (4) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (4) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + (2) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (2) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 14 = ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + (2) * ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (2) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (2) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (2) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (5) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 15 = ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + (2) * ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (2) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (2) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (2) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (5) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 16 = (2) * ((6) * v 2 + (-3) * v 4 + (8) * v 8 + (-7) * v 9 + (-7) * v 10 + (-16) * v 11 + (-9) * v 13 + (14) * v 14 + (-8) * v 16 + (-2) * v 18 + (-3) * v 19 + (-13) * q + (16) * v 22 + (-19) * v 23 + (-7) * v 24 + (-7) * v 25) + ((-7) * v 2 + (4) * v 4 + (-5) * v 8 + (7) * v 9 + (7) * v 10 + (10) * v 11 + (4) * v 13 + (-11) * v 14 + (4) * v 16 + (2) * v 18 + (2) * v 19 + (8) * q + (-11) * v 22 + (11) * v 23 + (5) * v 24 + (6) * v 25) + (3) * ((-7) * v 2 + (3) * v 4 + (6) * v 8 + (7) * v 9 + (7) * v 10 + (-2) * v 11 + (-7) * v 13 + (-1) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (4) * q + (4) * v 22 + (-3) * v 23 + (-1) * v 24 + (6) * v 25) + (5) * ((-3) * v 2 + (2) * v 4 + (5) * v 8 + (7) * v 9 + (7) * v 10 + (-4) * v 11 + (-5) * v 13 + (2) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (5) * q + (4) * v 22 + (-4) * v 23 + (-2) * v 24 + (6) * v 25) + (2) * ((2) * v 2 + (-1) * v 4 + v 8 + (-3) * v 11 + (-2) * v 13 + (2) * v 14 + (-2) * v 16 + (-1) * v 18 + (-1) * v 19 + (3) * v 22 + (-4) * v 23 + (-1) * v 24 + v 25) + (2) * ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (14) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + (10) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (8) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (8) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (9) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (6) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + ((13) * v 2 + (-6) * v 4 + (-13) * v 8 + (-14) * v 9 + (-14) * v 10 + (8) * v 11 + (13) * v 13 + (13) * v 16 + (-5) * v 18 + (10) * v 19 + (-10) * q + (-9) * v 22 + (11) * v 23 + (2) * v 24 + (-13) * v 25) + (7) * ((-1) * v 2 + (-10) * v 8 + (-2) * v 9 + (-2) * v 10 + (15) * v 11 + (11) * v 13 + (-11) * v 14 + (10) * v 16 + (-2) * v 18 + (7) * v 19 + (3) * q + (-14) * v 22 + (16) * v 23 + (6) * v 24 + (-2) * v 25) + (4) * ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + (10) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (9) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + (3) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (2) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 17 = ((-4) * v 2 + (2) * v 4 + (-1) * v 6 + (-1) * v 7 + (8) * v 8 + (4) * v 9 + (4) * v 10 + (-7) * v 11 + (-8) * v 13 + (4) * v 14 + (-7) * v 16 + v 17 + (2) * v 18 + (-5) * v 19 + (2) * q + v 21 + (9) * v 22 + (-8) * v 23 + (-3) * v 24 + (3) * v 25) + ((8) * v 2 + (-4) * v 4 + (2) * v 8 + (-7) * v 9 + (-7) * v 10 + (-8) * v 11 + (-2) * v 13 + (10) * v 14 + (-3) * v 16 + (-3) * v 18 + (-9) * q + v 21 + (9) * v 22 + (-10) * v 23 + (-5) * v 24 + (-8) * v 25) + (2) * ((-3) * v 2 + (2) * v 4 + (2) * v 9 + (2) * v 10 + (3) * v 11 + v 13 + (-3) * v 14 + v 18 + (-1) * v 19 + (2) * q + v 21 + (-2) * v 22 + (3) * v 23 + (2) * v 25) + ((-7) * v 2 + (3) * v 4 + (6) * v 8 + (7) * v 9 + (7) * v 10 + (-2) * v 11 + (-7) * v 13 + (-1) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (4) * q + (4) * v 22 + (-3) * v 23 + (-1) * v 24 + (6) * v 25) + ((2) * v 2 + (-1) * v 4 + v 8 + (-3) * v 11 + (-2) * v 13 + (2) * v 14 + (-2) * v 16 + (-1) * v 18 + (-1) * v 19 + (3) * v 22 + (-4) * v 23 + (-1) * v 24 + v 25) + ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + (3) * ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (3) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + (9) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + (6) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (2) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (2) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (3) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (8) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + ((5) * v 2 + (-2) * v 4 + v 6 + v 7 + (-6) * v 8 + (-3) * v 9 + (-3) * v 10 + (4) * v 11 + (7) * v 13 + (-3) * v 14 + (5) * v 16 + (-3) * v 18 + (6) * v 19 + q + (-2) * v 21 + (-7) * v 22 + (5) * v 23 + (3) * v 24 + (-3) * v 25) + (2) * ((14) * v 2 + (-4) * v 4 + (-8) * v 8 + (-11) * v 9 + (-11) * v 10 + (3) * v 11 + (8) * v 13 + (2) * v 14 + (9) * v 16 + (-3) * v 18 + (10) * v 19 + (-14) * q + (-1) * v 21 + (-5) * v 22 + (5) * v 23 + (-1) * v 24 + (-14) * v 25) + (4) * ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + (4) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (2) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + (8) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (6) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 18 = ((-7) * v 2 + (4) * v 4 + (-5) * v 8 + (7) * v 9 + (7) * v 10 + (10) * v 11 + (4) * v 13 + (-11) * v 14 + (4) * v 16 + (2) * v 18 + (2) * v 19 + (8) * q + (-11) * v 22 + (11) * v 23 + (5) * v 24 + (6) * v 25) + ((-3) * v 2 + (2) * v 4 + (5) * v 8 + (7) * v 9 + (7) * v 10 + (-4) * v 11 + (-5) * v 13 + (2) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (5) * q + (4) * v 22 + (-4) * v 23 + (-2) * v 24 + (6) * v 25) + ((2) * v 2 + (-1) * v 4 + v 8 + (-3) * v 11 + (-2) * v 13 + (2) * v 14 + (-2) * v 16 + (-1) * v 18 + (-1) * v 19 + (3) * v 22 + (-4) * v 23 + (-1) * v 24 + v 25) + (4) * ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + (2) * ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (4) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + (4) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + (9) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (4) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (4) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (9) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (9) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + (3) * ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + (3) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (3) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + (3) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (7) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 19 = ((-7) * v 2 + (3) * v 4 + (6) * v 8 + (7) * v 9 + (7) * v 10 + (-2) * v 11 + (-7) * v 13 + (-1) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (4) * q + (4) * v 22 + (-3) * v 23 + (-1) * v 24 + (6) * v 25) + ((-3) * v 2 + (2) * v 4 + (5) * v 8 + (7) * v 9 + (7) * v 10 + (-4) * v 11 + (-5) * v 13 + (2) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (5) * q + (4) * v 22 + (-4) * v 23 + (-2) * v 24 + (6) * v 25) + ((2) * v 2 + (-1) * v 4 + v 8 + (-3) * v 11 + (-2) * v 13 + (2) * v 14 + (-2) * v 16 + (-1) * v 18 + (-1) * v 19 + (3) * v 22 + (-4) * v 23 + (-1) * v 24 + v 25) + (3) * ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + (3) * ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (7) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + (3) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + (8) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (8) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (8) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (9) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (8) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + (2) * ((-1) * v 2 + (-10) * v 8 + (-2) * v 9 + (-2) * v 10 + (15) * v 11 + (11) * v 13 + (-11) * v 14 + (10) * v 16 + (-2) * v 18 + (7) * v 19 + (3) * q + (-14) * v 22 + (16) * v 23 + (6) * v 24 + (-2) * v 25) + ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + (3) * ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + (5) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (5) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + (3) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (9) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 20 = ((6) * v 2 + (-3) * v 4 + (8) * v 8 + (-7) * v 9 + (-7) * v 10 + (-16) * v 11 + (-9) * v 13 + (14) * v 14 + (-8) * v 16 + (-2) * v 18 + (-3) * v 19 + (-13) * q + (16) * v 22 + (-19) * v 23 + (-7) * v 24 + (-7) * v 25) + ((-7) * v 2 + (4) * v 4 + (-5) * v 8 + (7) * v 9 + (7) * v 10 + (10) * v 11 + (4) * v 13 + (-11) * v 14 + (4) * v 16 + (2) * v 18 + (2) * v 19 + (8) * q + (-11) * v 22 + (11) * v 23 + (5) * v 24 + (6) * v 25) + ((-7) * v 2 + (3) * v 4 + (6) * v 8 + (7) * v 9 + (7) * v 10 + (-2) * v 11 + (-7) * v 13 + (-1) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (4) * q + (4) * v 22 + (-3) * v 23 + (-1) * v 24 + (6) * v 25) + (4) * ((-3) * v 2 + (2) * v 4 + (5) * v 8 + (7) * v 9 + (7) * v 10 + (-4) * v 11 + (-5) * v 13 + (2) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (5) * q + (4) * v 22 + (-4) * v 23 + (-2) * v 24 + (6) * v 25) + ((2) * v 2 + (-1) * v 4 + v 8 + (-3) * v 11 + (-2) * v 13 + (2) * v 14 + (-2) * v 16 + (-1) * v 18 + (-1) * v 19 + (3) * v 22 + (-4) * v 23 + (-1) * v 24 + v 25) + (6) * ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + (4) * ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (11) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + (5) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + (16) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (13) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (13) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (15) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (14) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + (4) * ((-1) * v 2 + (-10) * v 8 + (-2) * v 9 + (-2) * v 10 + (15) * v 11 + (11) * v 13 + (-11) * v 14 + (10) * v 16 + (-2) * v 18 + (7) * v 19 + (3) * q + (-14) * v 22 + (16) * v 23 + (6) * v 24 + (-2) * v 25) + ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + (5) * ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + (9) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (9) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + (5) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (9) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 21 = (2) * ((6) * v 2 + (-3) * v 4 + (8) * v 8 + (-7) * v 9 + (-7) * v 10 + (-16) * v 11 + (-9) * v 13 + (14) * v 14 + (-8) * v 16 + (-2) * v 18 + (-3) * v 19 + (-13) * q + (16) * v 22 + (-19) * v 23 + (-7) * v 24 + (-7) * v 25) + (2) * ((-7) * v 2 + (4) * v 4 + (-5) * v 8 + (7) * v 9 + (7) * v 10 + (10) * v 11 + (4) * v 13 + (-11) * v 14 + (4) * v 16 + (2) * v 18 + (2) * v 19 + (8) * q + (-11) * v 22 + (11) * v 23 + (5) * v 24 + (6) * v 25) + (2) * ((-3) * v 2 + (2) * v 4 + (2) * v 9 + (2) * v 10 + (3) * v 11 + v 13 + (-3) * v 14 + v 18 + (-1) * v 19 + (2) * q + v 21 + (-2) * v 22 + (3) * v 23 + (2) * v 25) + (4) * ((-7) * v 2 + (3) * v 4 + (6) * v 8 + (7) * v 9 + (7) * v 10 + (-2) * v 11 + (-7) * v 13 + (-1) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (4) * q + (4) * v 22 + (-3) * v 23 + (-1) * v 24 + (6) * v 25) + (6) * ((-3) * v 2 + (2) * v 4 + (5) * v 8 + (7) * v 9 + (7) * v 10 + (-4) * v 11 + (-5) * v 13 + (2) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (5) * q + (4) * v 22 + (-4) * v 23 + (-2) * v 24 + (6) * v 25) + (2) * ((2) * v 2 + (-1) * v 4 + v 8 + (-3) * v 11 + (-2) * v 13 + (2) * v 14 + (-2) * v 16 + (-1) * v 18 + (-1) * v 19 + (3) * v 22 + (-4) * v 23 + (-1) * v 24 + v 25) + (5) * ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + (4) * ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (18) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + (6) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + (19) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (14) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (14) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (15) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (15) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + ((-12) * v 2 + (4) * v 4 + (13) * v 8 + (14) * v 9 + (14) * v 10 + (-10) * v 11 + (-12) * v 13 + (-1) * v 14 + (-13) * v 16 + (4) * v 18 + (-11) * v 19 + (13) * q + (9) * v 22 + (-10) * v 23 + (-1) * v 24 + (15) * v 25) + ((14) * v 2 + (-4) * v 4 + (-8) * v 8 + (-11) * v 9 + (-11) * v 10 + (3) * v 11 + (8) * v 13 + (2) * v 14 + (9) * v 16 + (-3) * v 18 + (10) * v 19 + (-14) * q + (-1) * v 21 + (-5) * v 22 + (5) * v 23 + (-1) * v 24 + (-14) * v 25) + (8) * ((-1) * v 2 + (-10) * v 8 + (-2) * v 9 + (-2) * v 10 + (15) * v 11 + (11) * v 13 + (-11) * v 14 + (10) * v 16 + (-2) * v 18 + (7) * v 19 + (3) * q + (-14) * v 22 + (16) * v 23 + (6) * v 24 + (-2) * v 25) + ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + (7) * ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + (17) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (14) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + (10) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (7) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 22 = ((-7) * v 2 + (4) * v 4 + (-5) * v 8 + (7) * v 9 + (7) * v 10 + (10) * v 11 + (4) * v 13 + (-11) * v 14 + (4) * v 16 + (2) * v 18 + (2) * v 19 + (8) * q + (-11) * v 22 + (11) * v 23 + (5) * v 24 + (6) * v 25) + ((-7) * v 2 + (3) * v 4 + (6) * v 8 + (7) * v 9 + (7) * v 10 + (-2) * v 11 + (-7) * v 13 + (-1) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (4) * q + (4) * v 22 + (-3) * v 23 + (-1) * v 24 + (6) * v 25) + (3) * ((-3) * v 2 + (2) * v 4 + (5) * v 8 + (7) * v 9 + (7) * v 10 + (-4) * v 11 + (-5) * v 13 + (2) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (5) * q + (4) * v 22 + (-4) * v 23 + (-2) * v 24 + (6) * v 25) + (2) * ((2) * v 2 + (-1) * v 4 + v 8 + (-3) * v 11 + (-2) * v 13 + (2) * v 14 + (-2) * v 16 + (-1) * v 18 + (-1) * v 19 + (3) * v 22 + (-4) * v 23 + (-1) * v 24 + v 25) + (7) * ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + (5) * ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (10) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + (7) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + (19) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (19) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (19) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (24) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (23) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + (2) * ((-1) * v 2 + (-10) * v 8 + (-2) * v 9 + (-2) * v 10 + (15) * v 11 + (11) * v 13 + (-11) * v 14 + (10) * v 16 + (-2) * v 18 + (7) * v 19 + (3) * q + (-14) * v 22 + (16) * v 23 + (6) * v 24 + (-2) * v 25) + ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + (7) * ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + (7) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (11) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + (7) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (13) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 23 = ((8) * v 2 + (-4) * v 4 + (2) * v 8 + (-7) * v 9 + (-7) * v 10 + (-8) * v 11 + (-2) * v 13 + (10) * v 14 + (-3) * v 16 + (-3) * v 18 + (-9) * q + v 21 + (9) * v 22 + (-10) * v 23 + (-5) * v 24 + (-8) * v 25) + ((-3) * v 2 + (2) * v 4 + (2) * v 9 + (2) * v 10 + (3) * v 11 + v 13 + (-3) * v 14 + v 18 + (-1) * v 19 + (2) * q + v 21 + (-2) * v 22 + (3) * v 23 + (2) * v 25) + ((2) * v 2 + (-1) * v 4 + v 8 + (-3) * v 11 + (-2) * v 13 + (2) * v 14 + (-2) * v 16 + (-1) * v 18 + (-1) * v 19 + (3) * v 22 + (-4) * v 23 + (-1) * v 24 + v 25) + (7) * ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + (11) * ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (3) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + (15) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + (9) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (10) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (10) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (14) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (18) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + (2) * ((14) * v 2 + (-4) * v 4 + (-8) * v 8 + (-11) * v 9 + (-11) * v 10 + (3) * v 11 + (8) * v 13 + (2) * v 14 + (9) * v 16 + (-3) * v 18 + (10) * v 19 + (-14) * q + (-1) * v 21 + (-5) * v 22 + (5) * v 23 + (-1) * v 24 + (-14) * v 25) + (7) * ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + (5) * ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + (3) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (3) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + (9) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (21) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  refine ⟨?_, ?_⟩
  · change v 24 = ((-7) * v 2 + (4) * v 4 + (-5) * v 8 + (7) * v 9 + (7) * v 10 + (10) * v 11 + (4) * v 13 + (-11) * v 14 + (4) * v 16 + (2) * v 18 + (2) * v 19 + (8) * q + (-11) * v 22 + (11) * v 23 + (5) * v 24 + (6) * v 25) + ((2) * v 2 + (-1) * v 4 + v 8 + (-3) * v 11 + (-2) * v 13 + (2) * v 14 + (-2) * v 16 + (-1) * v 18 + (-1) * v 19 + (3) * v 22 + (-4) * v 23 + (-1) * v 24 + v 25) + (10) * ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + (8) * ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (5) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + (10) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + (11) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (12) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (12) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (20) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (20) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + (3) * ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + (7) * ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + (3) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (5) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + (7) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (21) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
    omega
  change v 25 = (2) * ((-3) * v 2 + (2) * v 4 + (2) * v 9 + (2) * v 10 + (3) * v 11 + v 13 + (-3) * v 14 + v 18 + (-1) * v 19 + (2) * q + v 21 + (-2) * v 22 + (3) * v 23 + (2) * v 25) + ((-7) * v 2 + (3) * v 4 + (6) * v 8 + (7) * v 9 + (7) * v 10 + (-2) * v 11 + (-7) * v 13 + (-1) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (4) * q + (4) * v 22 + (-3) * v 23 + (-1) * v 24 + (6) * v 25) + ((-3) * v 2 + (2) * v 4 + (5) * v 8 + (7) * v 9 + (7) * v 10 + (-4) * v 11 + (-5) * v 13 + (2) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (5) * q + (4) * v 22 + (-4) * v 23 + (-2) * v 24 + (6) * v 25) + (5) * ((2) * v 2 + (-1) * v 4 + v 8 + (-3) * v 11 + (-2) * v 13 + (2) * v 14 + (-2) * v 16 + (-1) * v 18 + (-1) * v 19 + (3) * v 22 + (-4) * v 23 + (-1) * v 24 + v 25) + (11) * ((-2) * v 2 + v 4 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-1) * v 11 + (-2) * v 13 + (-1) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (3) * q + v 22 + (-1) * v 23 + (3) * v 25) + (15) * ((-2) * v 2 + (2) * v 8 + (3) * v 9 + (3) * v 10 + (-3) * v 11 + (-3) * v 13 + (-3) * v 16 + (-2) * v 19 + (3) * q + (2) * v 22 + (-3) * v 23 + (4) * v 25) + (11) * ((-9) * v 2 + (4) * v 4 + (7) * v 8 + (11) * v 9 + (11) * v 10 + (-4) * v 11 + (-7) * v 13 + (-2) * v 14 + (-7) * v 16 + (4) * v 18 + (-7) * v 19 + (9) * q + (3) * v 22 + (-4) * v 23 + (11) * v 25) + (21) * ((2) * v 2 + (-1) * v 4 + (-1) * v 8 + (-4) * v 9 + (-4) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + v 19 + (-1) * q + (-1) * v 22 + v 23 + v 24 + (-1) * v 25) + (22) * ((-4) * v 2 + v 4 + v 8 + (3) * v 9 + (3) * v 10 + v 11 + (-1) * v 13 + (-3) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (3) * q + (-1) * v 22 + v 23 + v 24 + (3) * v 25) + (29) * ((-2) * v 2 + v 4 + v 8 + (3) * v 9 + (2) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (29) * ((-2) * v 2 + v 4 + v 8 + (2) * v 9 + (3) * v 10 + (-1) * v 13 + (-1) * v 14 + (-1) * v 16 + v 18 + (-1) * v 19 + (2) * q + (2) * v 25) + (31) * ((-1) * v 2 + (-1) * v 14 + v 19 + (-1) * q + (-1) * v 24 + (-1) * v 25) + (34) * ((7) * v 2 + (-2) * v 4 + (-4) * v 8 + (-6) * v 9 + (-6) * v 10 + (2) * v 11 + (4) * v 13 + (3) * v 14 + (4) * v 16 + (-2) * v 18 + (3) * v 19 + (-5) * q + (-1) * v 22 + (2) * v 23 + (-6) * v 25) + (2) * ((14) * v 2 + (-4) * v 4 + (-8) * v 8 + (-11) * v 9 + (-11) * v 10 + (3) * v 11 + (8) * v 13 + (2) * v 14 + (9) * v 16 + (-3) * v 18 + (10) * v 19 + (-14) * q + (-1) * v 21 + (-5) * v 22 + (5) * v 23 + (-1) * v 24 + (-14) * v 25) + (2) * ((-1) * v 2 + (-10) * v 8 + (-2) * v 9 + (-2) * v 10 + (15) * v 11 + (11) * v 13 + (-11) * v 14 + (10) * v 16 + (-2) * v 18 + (7) * v 19 + (3) * q + (-14) * v 22 + (16) * v 23 + (6) * v 24 + (-2) * v 25) + (8) * ((-11) * v 2 + (5) * v 4 + (5) * v 8 + (10) * v 9 + (10) * v 10 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (4) * v 18 + (-5) * v 19 + (8) * q + v 22 + (7) * v 25) + (12) * ((3) * v 8 + (-3) * v 11 + (-2) * v 13 + (3) * v 14 + (-2) * v 16 + v 18 + (-2) * v 19 + (-1) * q + (3) * v 22 + (-3) * v 23 + (-1) * v 24 + (-1) * v 25) + (10) * ((16) * v 2 + (-6) * v 4 + (-8) * v 8 + (-16) * v 9 + (-16) * v 10 + v 11 + (8) * v 13 + (8) * v 14 + (8) * v 16 + (-5) * v 18 + (9) * v 19 + (-15) * q + v 23 + (-3) * v 24 + (-17) * v 25) + (12) * ((6) * v 2 + (-3) * v 4 + (-2) * v 8 + (-9) * v 9 + (-9) * v 10 + (-2) * v 11 + (2) * v 13 + (4) * v 14 + (2) * v 16 + (-4) * v 18 + (2) * v 19 + (-6) * q + v 22 + (-2) * v 23 + v 24 + (-5) * v 25) + (16) * ((-10) * v 2 + (3) * v 4 + (4) * v 8 + (11) * v 9 + (11) * v 10 + (-1) * v 11 + (-5) * v 13 + (-5) * v 14 + (-5) * v 16 + (3) * v 18 + (-5) * v 19 + (9) * q + (-1) * v 23 + v 24 + (10) * v 25) + (34) * ((3) * v 2 + (-1) * v 4 + (-2) * v 8 + (-3) * v 9 + (-3) * v 10 + v 11 + (2) * v 13 + v 14 + (2) * v 16 + (-1) * v 18 + (2) * v 19 + (-3) * q + (-1) * v 22 + v 23 + (-3) * v 25)
  omega
theorem prove_claim_93 : claim_93 := by
  intro v
  constructor
  · rintro ⟨a, ha⟩
    exact maNecessary v a ha
  · rintro ⟨h0,h1,h2,h3,q,h4⟩
    exact ⟨_,maSufficient v q h0 h1 h2 h3 h4⟩


/- Remaining irreps of Co0: 81 factoring through Co1, then 54 spin.
Rows give the corresponding restricted multiplicities, obtained from ordinary
character inner products with exactly the class fusion above. -/
def maOther : List (List ℤ) := [
  [0, 0, 0, 0, 1, 1, 0, 1, 2, 4, 4, 8, 8, 2, 8, 8, 7, 9, 10, 15, 17, 18, 27, 33, 33, 65],
  [1, 4, 0, 0, 4, 4, 8, 8, 12, 1, 1, 3, 3, 8, 2, 2, 22, 10, 10, 20, 26, 34, 38, 22, 23, 62],
  [0, 0, 1, 1, 0, 0, 0, 1, 0, 10, 10, 9, 9, 6, 9, 9, 3, 23, 15, 12, 18, 18, 29, 52, 44, 76],
  [3, 17, 0, 0, 2, 2, 29, 24, 25, 2, 2, 2, 2, 15, 2, 2, 36, 14, 15, 25, 42, 64, 44, 25, 27, 69],
  [3, 4, 0, 0, 6, 6, 16, 6, 22, 2, 2, 3, 3, 20, 2, 2, 30, 10, 21, 27, 43, 50, 60, 28, 36, 81],
  [2, 5, 1, 1, 2, 2, 14, 7, 16, 4, 4, 5, 5, 20, 5, 5, 29, 14, 23, 29, 45, 51, 60, 46, 54, 93],
  [0, 0, 1, 1, 1, 1, 0, 1, 1, 9, 9, 14, 14, 5, 15, 15, 7, 19, 19, 22, 27, 27, 46, 62, 62, 108],
  [0, 0, 1, 1, 1, 1, 0, 1, 1, 9, 9, 14, 14, 5, 15, 15, 7, 19, 19, 22, 27, 27, 46, 62, 62, 108],
  [3, 11, 0, 0, 3, 3, 30, 16, 30, 5, 5, 4, 4, 28, 4, 4, 41, 18, 29, 34, 62, 78, 75, 44, 54, 104],
  [0, 3, 0, 0, 2, 2, 9, 14, 9, 10, 10, 10, 10, 13, 10, 10, 22, 32, 23, 29, 40, 54, 58, 64, 58, 123],
  [0, 2, 0, 0, 5, 5, 10, 8, 14, 11, 11, 13, 13, 22, 14, 14, 30, 26, 34, 40, 64, 74, 98, 82, 92, 170],
  [6, 19, 0, 0, 8, 8, 50, 24, 56, 9, 9, 8, 8, 52, 8, 8, 78, 29, 54, 67, 119, 143, 149, 85, 107, 207],
  [0, 0, 2, 2, 3, 3, 3, 5, 6, 25, 25, 25, 25, 24, 26, 26, 22, 58, 49, 48, 70, 73, 113, 149, 141, 246],
  [0, 0, 2, 2, 6, 6, 6, 6, 13, 26, 26, 32, 32, 31, 34, 34, 33, 57, 64, 69, 102, 104, 161, 179, 185, 323],
  [0, 0, 3, 3, 6, 6, 4, 6, 12, 31, 31, 44, 44, 30, 47, 47, 35, 69, 75, 85, 113, 115, 184, 223, 227, 397],
  [0, 0, 3, 3, 9, 9, 9, 8, 17, 30, 30, 37, 37, 45, 39, 39, 48, 69, 82, 87, 132, 137, 215, 221, 235, 405],
  [1, 3, 3, 3, 12, 12, 28, 14, 42, 36, 36, 40, 40, 74, 43, 43, 79, 84, 113, 119, 193, 204, 289, 268, 293, 507],
  [6, 27, 0, 0, 21, 21, 87, 52, 104, 34, 34, 40, 40, 116, 40, 40, 172, 99, 150, 184, 300, 353, 415, 292, 339, 652],
  [2, 18, 1, 1, 23, 23, 58, 57, 78, 53, 53, 66, 66, 100, 67, 67, 161, 147, 164, 210, 310, 366, 455, 411, 430, 844],
  [0, 2, 2, 2, 23, 23, 22, 25, 45, 63, 63, 84, 84, 87, 86, 86, 117, 149, 171, 201, 288, 311, 462, 464, 486, 901],
  [0, 0, 4, 4, 18, 18, 14, 20, 32, 72, 72, 94, 94, 82, 98, 98, 96, 164, 177, 195, 275, 290, 450, 503, 516, 923],
  [0, 0, 8, 8, 16, 16, 16, 16, 31, 72, 72, 91, 91, 91, 96, 96, 96, 168, 183, 191, 278, 287, 455, 514, 530, 911],
  [0, 0, 6, 6, 19, 19, 16, 20, 35, 75, 75, 102, 102, 91, 106, 106, 105, 173, 193, 211, 298, 312, 489, 542, 562, 993],
  [1, 9, 5, 5, 21, 21, 46, 37, 67, 73, 73, 89, 89, 119, 93, 93, 148, 176, 207, 232, 351, 383, 531, 535, 563, 1010],
  [3, 12, 3, 3, 28, 28, 69, 37, 97, 62, 62, 76, 76, 153, 77, 77, 187, 155, 224, 251, 400, 433, 602, 496, 562, 1003],
  [3, 16, 2, 2, 26, 26, 78, 44, 106, 68, 68, 74, 74, 156, 78, 78, 188, 165, 227, 250, 408, 450, 592, 503, 559, 1006],
  [0, 1, 5, 5, 18, 18, 19, 28, 37, 100, 100, 111, 111, 99, 117, 117, 110, 224, 210, 226, 327, 350, 524, 629, 615, 1108],
  [0, 0, 8, 8, 27, 27, 25, 27, 50, 102, 102, 131, 131, 134, 138, 138, 147, 233, 265, 284, 414, 434, 679, 731, 765, 1338],
  [0, 4, 5, 5, 45, 45, 44, 43, 87, 117, 117, 158, 158, 171, 163, 163, 226, 273, 329, 385, 556, 594, 896, 880, 936, 1709],
  [0, 2, 8, 8, 40, 40, 38, 38, 76, 123, 123, 164, 164, 172, 170, 170, 208, 286, 336, 376, 544, 574, 884, 910, 960, 1714],
  [0, 2, 11, 11, 33, 33, 31, 40, 66, 153, 153, 190, 190, 168, 201, 201, 195, 344, 358, 394, 562, 591, 908, 1049, 1060, 1880],
  [0, 5, 6, 6, 53, 53, 56, 52, 105, 137, 137, 178, 178, 209, 184, 184, 265, 321, 387, 444, 653, 699, 1050, 1018, 1086, 1974],
  [3, 25, 4, 4, 59, 59, 105, 96, 164, 141, 141, 184, 184, 244, 188, 188, 361, 356, 425, 524, 764, 856, 1167, 1085, 1151, 2176],
  [7, 39, 2, 2, 66, 66, 159, 112, 227, 142, 142, 175, 175, 307, 178, 178, 436, 362, 475, 575, 886, 996, 1308, 1107, 1213, 2287],
  [0, 7, 11, 11, 56, 56, 68, 58, 126, 171, 171, 226, 226, 256, 237, 237, 315, 393, 482, 544, 800, 848, 1277, 1277, 1365, 2428],
  [0, 2, 13, 13, 51, 51, 54, 52, 103, 202, 202, 246, 246, 259, 261, 261, 283, 451, 505, 542, 805, 844, 1299, 1400, 1457, 2556],
  [0, 9, 10, 10, 58, 58, 76, 85, 132, 215, 215, 262, 262, 278, 272, 272, 341, 506, 540, 604, 882, 957, 1398, 1488, 1525, 2774],
  [4, 32, 7, 7, 72, 72, 154, 118, 224, 183, 183, 226, 226, 352, 233, 233, 466, 456, 572, 665, 1017, 1128, 1538, 1392, 1507, 2769],
  [0, 1, 19, 19, 57, 57, 49, 69, 106, 282, 282, 338, 338, 296, 357, 357, 327, 632, 634, 683, 979, 1029, 1592, 1871, 1873, 3321],
  [4, 30, 7, 7, 97, 97, 170, 124, 267, 229, 229, 291, 291, 431, 297, 297, 569, 558, 717, 834, 1265, 1384, 1945, 1745, 1900, 3496],
  [2, 16, 11, 11, 95, 95, 135, 97, 229, 241, 241, 310, 310, 421, 321, 321, 522, 565, 727, 825, 1246, 1332, 1960, 1823, 1985, 3569],
  [4, 31, 9, 9, 103, 103, 170, 135, 274, 254, 254, 328, 328, 448, 337, 337, 602, 616, 772, 908, 1356, 1482, 2096, 1936, 2086, 3842],
  [0, 17, 14, 14, 102, 102, 122, 122, 224, 309, 309, 396, 396, 430, 412, 412, 562, 719, 826, 957, 1393, 1501, 2211, 2239, 2346, 4277],
  [0, 2, 26, 26, 90, 90, 79, 93, 167, 350, 350, 450, 450, 427, 472, 472, 490, 799, 876, 958, 1377, 1446, 2248, 2476, 2555, 4522],
  [2, 21, 16, 16, 111, 111, 160, 137, 271, 331, 331, 414, 414, 515, 428, 428, 644, 783, 927, 1051, 1562, 1683, 2455, 2413, 2555, 4625],
  [1, 15, 28, 28, 140, 140, 158, 159, 302, 475, 475, 610, 610, 638, 636, 636, 782, 1099, 1248, 1406, 2040, 2170, 3262, 3418, 3564, 6400],
  [0, 9, 32, 32, 150, 150, 133, 159, 283, 524, 524, 688, 688, 645, 720, 720, 795, 1198, 1331, 1503, 2148, 2276, 3483, 3756, 3889, 6987],
  [2, 24, 30, 30, 185, 185, 236, 198, 421, 555, 555, 709, 709, 843, 740, 740, 1025, 1284, 1550, 1741, 2584, 2752, 4103, 4072, 4336, 7763],
  [2, 25, 29, 29, 186, 186, 236, 209, 423, 564, 564, 721, 721, 841, 747, 747, 1035, 1322, 1561, 1759, 2596, 2774, 4119, 4121, 4357, 7853],
  [2, 24, 31, 31, 183, 183, 238, 203, 421, 565, 565, 718, 718, 849, 749, 749, 1028, 1311, 1565, 1753, 2602, 2774, 4128, 4126, 4378, 7839],
  [1, 17, 36, 36, 180, 180, 196, 197, 378, 598, 598, 774, 774, 810, 806, 806, 990, 1385, 1584, 1782, 2584, 2744, 4146, 4328, 4524, 8114],
  [4, 40, 24, 24, 224, 224, 292, 248, 516, 580, 580, 754, 754, 930, 778, 778, 1219, 1373, 1680, 1957, 2885, 3109, 4554, 4352, 4655, 8501],
  [1, 19, 36, 36, 198, 198, 214, 217, 412, 639, 639, 828, 828, 872, 860, 860, 1079, 1484, 1699, 1920, 2786, 2967, 4470, 4631, 4845, 8726],
  [2, 25, 34, 34, 202, 202, 252, 225, 454, 644, 644, 809, 809, 928, 846, 846, 1123, 1482, 1736, 1946, 2878, 3069, 4574, 4635, 4887, 8764],
  [1, 25, 31, 31, 214, 214, 231, 234, 445, 638, 638, 848, 848, 887, 879, 879, 1144, 1486, 1734, 1998, 2885, 3088, 4624, 4696, 4943, 8978],
  [4, 46, 31, 31, 219, 219, 318, 278, 538, 640, 640, 817, 817, 994, 847, 847, 1270, 1518, 1808, 2070, 3062, 3310, 4804, 4722, 5006, 9088],
  [0, 8, 49, 49, 184, 184, 160, 202, 344, 739, 739, 940, 940, 852, 989, 989, 1004, 1672, 1790, 1982, 2834, 2988, 4606, 5148, 5266, 9386],
  [5, 51, 36, 36, 253, 253, 358, 299, 613, 705, 705, 908, 908, 1127, 944, 944, 1435, 1663, 2030, 2328, 3455, 3718, 5427, 5268, 5627, 10178],
  [0, 8, 57, 57, 207, 207, 190, 218, 397, 830, 830, 1042, 1042, 991, 1099, 1099, 1138, 1870, 2033, 2229, 3220, 3381, 5223, 5782, 5945, 10527],
  [0, 12, 53, 53, 226, 226, 216, 233, 440, 811, 811, 1046, 1046, 1030, 1099, 1099, 1216, 1843, 2076, 2303, 3333, 3513, 5397, 5787, 6023, 10711],
  [6, 54, 35, 35, 273, 273, 393, 317, 668, 752, 752, 959, 959, 1220, 995, 995, 1547, 1771, 2173, 2488, 3710, 3992, 5819, 5595, 5989, 10842],
  [1, 32, 43, 43, 251, 251, 291, 288, 542, 805, 805, 1030, 1030, 1112, 1073, 1073, 1392, 1867, 2141, 2433, 3545, 3790, 5658, 5816, 6089, 10987],
  [0, 9, 62, 62, 229, 229, 198, 239, 429, 874, 874, 1142, 1142, 1043, 1200, 1200, 1237, 1985, 2185, 2428, 3465, 3642, 5637, 6214, 6412, 11402],
  [2, 26, 54, 54, 266, 266, 302, 286, 568, 873, 873, 1118, 1118, 1216, 1170, 1170, 1468, 2012, 2332, 2612, 3822, 4054, 6122, 6326, 6644, 11868],
  [0, 14, 64, 64, 251, 251, 237, 275, 490, 970, 970, 1232, 1232, 1170, 1296, 1296, 1381, 2201, 2402, 2663, 3833, 4044, 6201, 6812, 7009, 12487],
  [0, 20, 59, 59, 271, 271, 275, 290, 546, 966, 966, 1234, 1234, 1234, 1297, 1297, 1477, 2194, 2469, 2754, 3996, 4227, 6440, 6866, 7141, 12744],
  [1, 29, 58, 58, 278, 278, 319, 308, 597, 954, 954, 1216, 1216, 1295, 1276, 1276, 1554, 2185, 2510, 2801, 4100, 4350, 6564, 6853, 7177, 12803],
  [0, 24, 61, 61, 276, 276, 295, 315, 572, 998, 998, 1275, 1275, 1282, 1335, 1335, 1537, 2289, 2557, 2848, 4126, 4380, 6633, 7091, 7357, 13158],
  [1, 27, 62, 62, 303, 303, 319, 334, 624, 1042, 1042, 1334, 1334, 1362, 1396, 1396, 1657, 2392, 2695, 3027, 4389, 4660, 7049, 7451, 7750, 13901],
  [0, 18, 74, 74, 321, 321, 300, 340, 620, 1172, 1172, 1504, 1504, 1450, 1578, 1578, 1732, 2666, 2954, 3292, 4742, 5008, 7680, 8306, 8596, 15344],
  [1, 34, 73, 73, 367, 367, 397, 390, 766, 1207, 1207, 1564, 1564, 1646, 1637, 1637, 2002, 2771, 3209, 3605, 5251, 5568, 8430, 8752, 9189, 16433],
  [3, 54, 68, 68, 397, 397, 492, 443, 889, 1228, 1228, 1574, 1574, 1793, 1642, 1642, 2211, 2847, 3364, 3799, 5594, 5969, 8896, 8969, 9483, 17027],
  [1, 39, 85, 85, 442, 442, 468, 469, 908, 1455, 1455, 1877, 1877, 1962, 1963, 1963, 2392, 3339, 3838, 4316, 6280, 6664, 10094, 10502, 11002, 19712],
  [0, 29, 93, 93, 426, 426, 412, 454, 840, 1512, 1512, 1952, 1952, 1904, 2049, 2049, 2300, 3442, 3856, 4320, 6230, 6591, 10061, 10783, 11195, 20020],
  [2, 57, 74, 74, 465, 465, 521, 520, 987, 1443, 1443, 1878, 1878, 1999, 1952, 1952, 2536, 3351, 3875, 4431, 6430, 6876, 10282, 10511, 11032, 19963],
  [1, 39, 91, 91, 451, 451, 475, 487, 926, 1533, 1533, 1967, 1967, 2024, 2059, 2059, 2458, 3513, 3990, 4478, 6506, 6902, 10458, 10993, 11469, 20542],
  [2, 47, 91, 91, 486, 486, 522, 519, 1006, 1564, 1564, 2016, 2016, 2136, 2107, 2107, 2624, 3602, 4150, 4684, 6820, 7248, 10944, 11324, 11873, 21310],
  [1, 39, 94, 94, 469, 469, 491, 507, 959, 1599, 1599, 2050, 2050, 2109, 2144, 2144, 2555, 3667, 4158, 4660, 6769, 7182, 10887, 11453, 11944, 21396],
  [1, 41, 93, 93, 482, 482, 506, 507, 984, 1578, 1578, 2041, 2041, 2134, 2133, 2133, 2600, 3625, 4174, 4692, 6824, 7238, 10978, 11412, 11962, 21426],
  [2, 53, 95, 95, 490, 490, 547, 559, 1037, 1648, 1648, 2108, 2108, 2207, 2203, 2203, 2709, 3804, 4313, 4859, 7066, 7530, 11311, 11832, 12340, 22175],
  [0, 38, 105, 105, 508, 508, 503, 546, 1010, 1762, 1762, 2278, 2278, 2256, 2383, 2383, 2748, 4032, 4534, 5093, 7349, 7790, 11860, 12603, 13106, 23491],
  [6, 18, 0, 0, 3, 3, 34, 20, 32, 1, 1, 1, 1, 20, 1, 1, 42, 10, 17, 27, 47, 66, 51, 21, 27, 66],
  [0, 0, 0, 0, 2, 2, 2, 2, 4, 6, 6, 7, 7, 10, 7, 7, 12, 14, 16, 18, 28, 30, 44, 42, 44, 82],
  [0, 0, 1, 1, 2, 2, 2, 6, 4, 18, 18, 18, 18, 14, 18, 18, 16, 44, 32, 34, 46, 51, 74, 104, 92, 174],
  [0, 0, 1, 1, 3, 3, 2, 4, 6, 20, 20, 23, 23, 16, 25, 25, 18, 42, 40, 44, 62, 64, 98, 126, 122, 218],
  [5, 14, 0, 0, 10, 10, 40, 21, 51, 10, 10, 14, 14, 50, 12, 12, 81, 36, 59, 79, 125, 146, 169, 107, 127, 256],
  [0, 1, 1, 1, 7, 7, 10, 6, 19, 17, 17, 24, 24, 30, 26, 26, 39, 37, 54, 64, 96, 101, 148, 136, 152, 270],
  [2, 16, 0, 0, 7, 7, 42, 36, 44, 16, 16, 18, 18, 48, 18, 18, 76, 54, 63, 79, 127, 161, 169, 131, 143, 286],
  [0, 0, 2, 2, 6, 6, 2, 6, 8, 37, 37, 43, 43, 28, 47, 47, 30, 76, 70, 76, 108, 112, 178, 230, 224, 396],
  [0, 0, 2, 2, 6, 6, 2, 6, 8, 37, 37, 43, 43, 28, 47, 47, 30, 76, 70, 76, 108, 112, 178, 230, 224, 396],
  [0, 2, 1, 1, 16, 16, 20, 12, 34, 26, 26, 37, 37, 60, 37, 37, 78, 64, 95, 111, 169, 181, 271, 221, 253, 460],
  [0, 0, 3, 3, 8, 8, 4, 12, 12, 55, 55, 61, 61, 42, 65, 65, 46, 120, 102, 110, 154, 163, 252, 334, 316, 570],
  [0, 0, 3, 3, 12, 12, 7, 11, 19, 54, 54, 66, 66, 53, 71, 71, 60, 115, 119, 131, 188, 196, 309, 359, 364, 644],
  [0, 0, 3, 3, 12, 12, 7, 11, 19, 54, 54, 66, 66, 53, 71, 71, 60, 115, 119, 131, 188, 196, 309, 359, 364, 644],
  [4, 18, 0, 0, 19, 19, 62, 42, 82, 38, 38, 43, 43, 96, 43, 43, 144, 104, 135, 169, 265, 307, 373, 297, 325, 632],
  [1, 5, 1, 1, 22, 22, 33, 21, 55, 43, 42, 53, 53, 86, 54, 54, 115, 102, 138, 164, 250, 270, 388, 329, 364, 673],
  [1, 5, 1, 1, 22, 22, 33, 21, 55, 42, 43, 53, 53, 86, 54, 54, 115, 102, 138, 164, 250, 270, 388, 329, 364, 673],
  [0, 9, 2, 2, 14, 14, 36, 41, 47, 57, 57, 62, 62, 80, 64, 64, 107, 146, 143, 163, 243, 282, 365, 381, 381, 718],
  [6, 30, 0, 0, 22, 22, 90, 60, 108, 36, 36, 44, 44, 116, 44, 44, 182, 108, 154, 196, 312, 372, 428, 314, 356, 698],
  [0, 3, 2, 2, 22, 22, 26, 25, 45, 57, 57, 69, 69, 90, 71, 71, 113, 136, 159, 181, 271, 294, 433, 411, 437, 800],
  [0, 0, 5, 5, 16, 16, 12, 16, 28, 64, 64, 86, 86, 76, 90, 90, 88, 146, 162, 178, 252, 264, 414, 462, 478, 844],
  [1, 11, 4, 4, 36, 36, 64, 52, 100, 97, 97, 123, 123, 168, 127, 127, 222, 236, 289, 335, 503, 553, 775, 729, 781, 1432],
  [0, 2, 8, 8, 40, 40, 38, 38, 76, 123, 123, 164, 164, 172, 170, 170, 208, 286, 336, 376, 544, 574, 884, 910, 960, 1714],
  [0, 2, 8, 8, 40, 40, 38, 38, 76, 123, 123, 164, 164, 172, 170, 170, 208, 286, 336, 376, 544, 574, 884, 910, 960, 1714],
  [0, 2, 9, 9, 42, 42, 40, 44, 80, 139, 139, 181, 181, 186, 187, 187, 224, 326, 367, 409, 589, 624, 957, 1007, 1049, 1880],
  [7, 33, 2, 2, 66, 66, 144, 92, 210, 121, 121, 150, 150, 284, 152, 152, 402, 308, 427, 519, 803, 895, 1197, 969, 1081, 2034],
  [1, 13, 8, 8, 47, 47, 78, 75, 126, 153, 153, 194, 194, 232, 200, 200, 298, 373, 424, 484, 712, 778, 1108, 1118, 1170, 2132],
  [2, 19, 6, 6, 52, 52, 96, 77, 149, 147, 147, 189, 189, 248, 197, 197, 327, 350, 435, 505, 757, 828, 1161, 1107, 1187, 2164],
  [0, 1, 16, 16, 47, 47, 36, 48, 85, 198, 198, 261, 261, 220, 277, 277, 255, 443, 481, 531, 751, 783, 1227, 1399, 1435, 2532],
  [0, 1, 16, 16, 47, 47, 36, 48, 85, 198, 198, 261, 261, 220, 277, 277, 255, 443, 481, 531, 751, 783, 1227, 1399, 1435, 2532],
  [0, 1, 16, 16, 47, 47, 36, 48, 85, 198, 198, 261, 261, 220, 277, 277, 255, 443, 481, 531, 751, 783, 1227, 1399, 1435, 2532],
  [0, 2, 14, 14, 56, 56, 50, 58, 106, 201, 201, 264, 264, 252, 276, 276, 300, 462, 518, 576, 824, 867, 1340, 1448, 1504, 2676],
  [0, 6, 12, 12, 61, 61, 66, 68, 130, 218, 218, 275, 275, 278, 289, 289, 338, 494, 554, 624, 906, 960, 1446, 1540, 1596, 2864],
  [8, 56, 8, 8, 122, 122, 256, 188, 378, 283, 283, 356, 356, 562, 366, 366, 770, 702, 908, 1078, 1644, 1825, 2478, 2186, 2384, 4420],
  [0, 10, 19, 19, 109, 109, 116, 114, 224, 351, 351, 451, 451, 478, 473, 473, 584, 800, 929, 1047, 1531, 1626, 2459, 2533, 2665, 4774],
  [0, 8, 28, 28, 116, 116, 112, 144, 228, 478, 478, 587, 587, 548, 615, 615, 652, 1092, 1135, 1259, 1807, 1923, 2915, 3265, 3309, 5948],
  [1, 16, 28, 28, 155, 155, 174, 171, 329, 502, 502, 644, 644, 694, 670, 670, 853, 1164, 1337, 1507, 2197, 2340, 3517, 3629, 3801, 6836],
  [3, 31, 29, 29, 197, 197, 258, 221, 458, 563, 563, 729, 729, 870, 755, 755, 1100, 1325, 1596, 1824, 2688, 2880, 4250, 4180, 4444, 8036],
  [4, 46, 30, 30, 216, 216, 316, 274, 532, 620, 620, 794, 794, 978, 822, 822, 1252, 1476, 1768, 2026, 3000, 3246, 4706, 4596, 4884, 8870],
  [0, 6, 49, 49, 179, 179, 150, 194, 330, 728, 728, 927, 927, 830, 975, 975, 974, 1646, 1756, 1942, 2770, 2914, 4508, 5066, 5174, 9216],
  [0, 13, 49, 49, 201, 201, 194, 223, 395, 751, 751, 966, 966, 926, 1012, 1012, 1107, 1718, 1890, 2104, 3024, 3199, 4892, 5324, 5496, 9814],
  [0, 8, 55, 55, 212, 212, 184, 226, 396, 821, 821, 1053, 1053, 972, 1105, 1105, 1148, 1866, 2025, 2245, 3211, 3382, 5221, 5773, 5931, 10570],
  [4, 52, 43, 43, 280, 280, 384, 346, 668, 858, 858, 1092, 1092, 1272, 1136, 1136, 1608, 2012, 2362, 2694, 3968, 4270, 6250, 6262, 6602, 11952],
  [0, 16, 60, 60, 247, 247, 236, 276, 486, 951, 951, 1208, 1208, 1140, 1270, 1270, 1360, 2158, 2348, 2614, 3758, 3974, 6070, 6666, 6852, 12242],
  [0, 24, 57, 57, 302, 302, 310, 310, 606, 980, 980, 1267, 1267, 1324, 1327, 1327, 1610, 2240, 2590, 2910, 4240, 4494, 6832, 7084, 7438, 13312],
  [2, 36, 62, 62, 331, 331, 374, 356, 708, 1052, 1052, 1372, 1372, 1474, 1434, 1434, 1814, 2426, 2844, 3212, 4686, 4980, 7500, 7692, 8108, 14530],
  [5, 62, 53, 53, 355, 355, 476, 428, 831, 1058, 1058, 1351, 1351, 1594, 1401, 1401, 2013, 2493, 2940, 3352, 4940, 5315, 7802, 7758, 8200, 14850],
  [4, 59, 60, 60, 401, 401, 502, 451, 903, 1194, 1194, 1527, 1527, 1766, 1589, 1589, 2213, 2780, 3290, 3746, 5516, 5906, 8752, 8732, 9238, 16682],
  [1, 36, 88, 88, 428, 428, 444, 470, 871, 1485, 1485, 1898, 1898, 1928, 1986, 1986, 2337, 3405, 3825, 4287, 6215, 6597, 10001, 10591, 11013, 19736],
  [7, 77, 72, 72, 508, 508, 648, 555, 1156, 1433, 1433, 1858, 1858, 2216, 1928, 1928, 2794, 3355, 4066, 4644, 6856, 7338, 10868, 10648, 11352, 20500],
  [0, 32, 104, 104, 471, 471, 462, 503, 930, 1665, 1665, 2142, 2142, 2118, 2246, 2246, 2548, 3801, 4260, 4760, 6878, 7279, 11112, 11874, 12336, 22044],
  [0, 36, 112, 112, 508, 508, 504, 541, 1012, 1783, 1783, 2305, 2305, 2288, 2417, 2417, 2756, 4071, 4593, 5137, 7425, 7854, 11985, 12769, 13291, 23738],
  [2, 56, 121, 121, 622, 622, 664, 666, 1286, 2053, 2053, 2651, 2651, 2772, 2769, 2769, 3382, 4724, 5422, 6098, 8864, 9408, 14240, 14830, 15526, 27826],
  [3, 84, 139, 139, 775, 775, 874, 853, 1649, 2513, 2513, 3220, 3220, 3456, 3364, 3364, 4249, 5788, 6673, 7529, 10995, 11709, 17587, 18139, 19021, 34176],
  [1, 71, 200, 200, 936, 936, 946, 1006, 1882, 3266, 3266, 4202, 4202, 4214, 4402, 4402, 5090, 7468, 8415, 9421, 13635, 14441, 21979, 23351, 24297, 43458]]
abbrev maVO := Fin 135 → ℤ
def maTail (y : maVO) (i : Fin 26) := (List.ofFn (fun j : Fin 135 =>
    y j * maG (maG maOther j.val) i.val)).sum
def maResAll (a : maVS) (b : maVO) (v : maVC) : Prop :=
  maRestriction a (fun i => v i - maTail b i)
def maHasLift (v : maVC) : Prop := ∃ (a : maVS) (b : maVO), maResAll a b v
def claim_123 : Prop := ∀ v : maVC, (∀ i, 0 ≤ v i) → maHasLift v →
  ∃ f : ℕ → maVS × maVO, Function.Injective f ∧ ∀ n, maResAll (f n).1 (f n).2 v
def maMove (a : maVS) (n : ℕ) : maVS := fun j =>
  if j.val = 20 ∨ j.val = 21 then a j + (n:ℤ)
  else if j.val = 0 ∨ j.val = 1 ∨ j.val = 3 then a j - (n:ℤ) else a j
set_option maxHeartbeats 1800000 in
theorem maMoveOK (a : maVS) (v : maVC) (n : ℕ) (ha : maRestriction a v) :
    maRestriction (maMove a n) v := by
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
  unfold maRestriction
  have r0 : maMove a n 0 = a 0 - (n:ℤ) := rfl
  have r1 : maMove a n 1 = a 1 - (n:ℤ) := rfl
  have r2 : maMove a n 2 = a 2 := rfl
  have r3 : maMove a n 3 = a 3 - (n:ℤ) := rfl
  have r4 : maMove a n 4 = a 4 := rfl
  have r5 : maMove a n 5 = a 5 := rfl
  have r6 : maMove a n 6 = a 6 := rfl
  have r7 : maMove a n 7 = a 7 := rfl
  have r8 : maMove a n 8 = a 8 := rfl
  have r9 : maMove a n 9 = a 9 := rfl
  have r10 : maMove a n 10 = a 10 := rfl
  have r11 : maMove a n 11 = a 11 := rfl
  have r12 : maMove a n 12 = a 12 := rfl
  have r13 : maMove a n 13 = a 13 := rfl
  have r14 : maMove a n 14 = a 14 := rfl
  have r15 : maMove a n 15 = a 15 := rfl
  have r16 : maMove a n 16 = a 16 := rfl
  have r17 : maMove a n 17 = a 17 := rfl
  have r18 : maMove a n 18 = a 18 := rfl
  have r19 : maMove a n 19 = a 19 := rfl
  have r20 : maMove a n 20 = a 20 + (n:ℤ) := rfl
  have r21 : maMove a n 21 = a 21 + (n:ℤ) := rfl
  have r22 : maMove a n 22 = a 22 := rfl
  have r23 : maMove a n 23 = a 23 := rfl
  have r24 : maMove a n 24 = a 24 := rfl
  have r25 : maMove a n 25 = a 25 := rfl
  have r26 : maMove a n 26 = a 26 := rfl
  have r27 : maMove a n 27 = a 27 := rfl
  have r28 : maMove a n 28 = a 28 := rfl
  have r29 : maMove a n 29 = a 29 := rfl
  have r30 : maMove a n 30 = a 30 := rfl
  have r31 : maMove a n 31 = a 31 := rfl
  simp only [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31]
  clear r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
  repeat' apply And.intro
  · rw [h0] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h1] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h2] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h3] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h4] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h5] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h6] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h7] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h8] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h9] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h10] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h11] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h12] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h13] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h14] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h15] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h16] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h17] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h18] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h19] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h20] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h21] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h22] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h23] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h24] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
  · rw [h25] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 <;> omega
theorem prove_claim_123 : claim_123 := by
  rintro v _ ⟨a,b,h⟩
  refine ⟨fun n => (maMove a n,b), ?_, fun n => maMoveOK a _ n h⟩
  intro i j hij
  have he := congrArg (fun z : maVS × maVO => z.1 20) hij
  change a 20 + (i:ℤ) = a 20 + (j:ℤ) at he
  omega
theorem maNewLiftPair : mLin [(-2, mas0), (1, mas1), (-11, mas2), (-4, mas3), (8, mas4), (6, mas5), (-7, mas6), (-3, mas7), (-7, mas8), (-3, mas9), (2, mas10), (-2, mas11), (-2, mas12), (-9, mas13), (2, mas14), (-4, mas15), (-2, mas16), (-2, mas17), (-1, mas18), (7, mas19), (-11, mat1), (5, mat2), (13, mat3), (-12, mat4), (14, mat5), (-1, mat6), (-11, mat7), (16, mat9), (6, mat10), (-10, mat11), (3, mat12)] = mLin [(1, mam2),(1, mam3)] := by decide +kernel
theorem maNewLiftSize : (([(-2, 0), (1, 1), (-11, 2), (-4, 3), (8, 4), (6, 5), (-7, 6), (-3, 7), (-7, 8), (-3, 9), (2, 10), (-2, 11), (-2, 12), (-9, 13), (2, 14), (-4, 15), (-2, 16), (-2, 17), (-1, 18), (7, 19), (-11, 20), (5, 21), (13, 22), (-12, 23), (14, 24), (-1, 25), (-11, 26), (16, 28), (6, 29), (-10, 30), (3, 31)] : List (ℤ × ℕ)).map (fun u => Int.natAbs u.1 * maG maSmallDimensions u.2)).sum = 35147130 := by decide +kernel
theorem maNewLiftSix : mLin [(-2, mas0), (-4, mas1), (6, mas2), (8, mas3), (2, mas4), (8, mas5), (-5, mas6), (6, mas8), (5, mas9), (1, mas10), (2, mas11), (2, mas12), (7, mas13), (-1, mas14), (1, mas15), (1, mas16), (1, mas17), (-4, mas19), (7, mat1), (-6, mat2), (-13, mat3), (13, mat4), (-8, mat5), (-10, mat6), (5, mat7), (3, mat8), (-8, mat9), (-2, mat10), (4, mat11), (-2, mat12)] = mam8 := by decide +kernel
theorem maNewLiftSevenBar : mLin [(3, mas0), (12, mas2), (4, mas3), (-7, mas4), (-7, mas5), (7, mas6), (2, mas7), (7, mas8), (7, mas9), (3, mas11), (3, mas12), (11, mas13), (-4, mas14), (3, mas15), (2, mas16), (3, mas17), (-6, mas19), (9, mat1), (-3, mat2), (-14, mat3), (14, mat4), (-11, mat5), (-2, mat6), (10, mat7), (-16, mat9), (-9, mat10), (11, mat11), (-3, mat12)] = mam10 := by decide +kernel

open Filter

/- Each index j refers to the j-th class in Table 1, starting with 0.
After resolving the pairs we refer to the 21 classes of Table 2.
The denominator of maHead is 24 * maScale. The recurrence is exactly
(2.11),(2.13) multiplied by q^(1/8)/eta^3. The negative eta entries
implement all three inverse Euler factors. -/
def maGid : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,11,12,13,14,15,16,17,17,18,18,19,19,20,20]
def maW (j : ℕ) := 1 + maG mam1 (2*j) / 2
def maDen := 24 * maScale
def maHead (n j : ℕ) : ℤ :=
  ((List.range (n+1)).map fun i =>
    maEta 0 [-1,-1,-1] (n-i) *
      (maW j * maScale * maBase i - 24 * maF (maG maGid j) i)).sum
theorem maHeadSum (n j : ℕ) : maHead n j = ∑ i ∈ Finset.range (n+1),
    maEta 0 [-1,-1,-1] (n-i) *
      (maW j * maScale * maBase i - 24 * maF (maG maGid j) i) := by
  have he : (List.range (n+1)).toFinset = Finset.range (n+1) := by ext; simp
  simpa only [maHead, he] using (List.sum_toFinset
    (fun i => maEta 0 [-1,-1,-1] (n-i) *
      (maW j * maScale * maBase i - 24 * maF (maG maGid j) i)) (List.nodup_range : (List.range (n+1)).Nodup)).symm

def maHC (n : ℕ) : mRow :=
  (List.range 26).flatMap fun j => [2*maHead n j, 0]
def maCharacter (v : maVC) : mRow :=
  mLin (List.ofFn fun i : Fin 26 => (maDen * (v i), maG maAtlas i.val))
def maVirtual (n : ℕ) (v : maVC) := maHC n = maCharacter v
def maEvenHead (v : maVC) : Prop :=
  v 2 = v 3 ∧ v 4 = v 5 ∧ v 9 = v 10 ∧ v 11 = v 12 ∧ v 14 = v 15 ∧
  ∀ i : Fin 26, i.val ∈ ([0,1,6,7,8,13,16,17,18,19,20,21,22,23,24,25] : List ℕ) →
    (2:ℤ) ∣ v i
def claim_1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ v, maVirtual n v ∧ ∀ i, 0 ≤ v i
def claim_3 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ v, maVirtual n v ∧ (∀ i, 0 ≤ v i) ∧ maEvenHead v
def claim_10 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ v, maVirtual n v
def claim_11 : Prop := ∀ n : ℕ, ∃ v, maVirtual n v ∧ maEvenHead v
def ma00 : maVC := fun i => if i.val = 1 then 1 else if i.val = 0 then -3 else 0
def claim_4 : Prop := maHasLift ma00 ∧ ∀ n : ℕ, ∃ v, maVirtual n v ∧ maHasLift v
def claim_51 : Prop := (∀ n : ℕ, 1 ≤ n → n ≤ 500 →
    ∃ v, maVirtual n v ∧ (∀ i, 0 ≤ v i) ∧ maEvenHead v) ∧
    (∃ v, maVirtual 0 v ∧ maEvenHead v ∧ ¬ (∀ i, 0 ≤ v i)) ∧ ¬ (∀ i, 0 ≤ ma00 i)
def ma00D : ℤ := (maG mam1 0 - 3 * maG mam0 0) / 2
def maEarly : List mRow := [
  mLin [(-2,mam0)],
  mLin [(1,mam2),(1,mam3)], mLin [(1,mam4),(1,mam5)], mLin [(1,mam9),(1,mam10)],
  mLin [(2,mam19)], mLin [(2,mam24)], mLin [(2,mam25),(2,mam21)],
  mLin [(2,mam25),(2,mam24),(2,mam23),(2,mam22),(2,mam18),(2,mam17)],
  mLin [(6,mam25),(2,mam24),(2,mam23),(4,mam22),(2,mam21),(2,mam20),(2,mam19),
    (2,mam16),(1,mam14),(1,mam15),(1,mam11),(1,mam12)],
  mLin [(10,mam25),(8,mam24),(8,mam23),(4,mam22),(4,mam21),(4,mam20),(2,mam19),
    (2,mam18),(2,mam17),(2,mam14),(2,mam15),(2,mam13),(2,mam9),(2,mam10),(2,mam8)]]
def claim_24 : Prop := ma00D = 20 ∧ (List.range 10).map maHC =
  maEarly.map (fun v => v.map (fun z => maDen*z))
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem prove_claim_24 : claim_24 := by unfold claim_24; decide +kernel
noncomputable def maHr (n j : ℕ) : ℝ := (maHead n j : ℝ) / maDen
noncomputable def maMult (n : ℕ) (i : Fin 26) : ℝ :=
  ∑ j ∈ Finset.range 26, maHr n j * ((maG (maG maAtlas i.val) (2*j) : ℤ):ℝ) /
      (2 * ((maG maCenters j:ℕ):ℝ))
def claim_17 : Prop := ∀ i : Fin 26,
  Tendsto (fun n => maMult n i) atTop atTop ∧ ∀ n : ℕ, 25 ≤ n → 0 < maMult n i
noncomputable def maK (n : ℕ) := Real.sqrt (8 * (n:ℝ)-1)
def claim_20 : Prop := ∀ j : Fin 26, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
  |maHr n j.val| ≤ C * (Real.exp (Real.pi * maK n / (2 * ((maG maOrders j.val:ℕ):ℝ))) / maK n)
def claim_55 : Prop := ∀ j : Fin 26, ∀ l m : ℤ,
    (∀ k, m * maScale ∣ l * maF (maG maGid j.val) k) → ∀ n,
      (m * maDen * 24) ∣ l * (24 * maHead n j.val - maW j.val * maHead n 0)
theorem prove_claim_55 : claim_55 := by
  intro j l m h n
  choose t ht using h
  refine ⟨∑ i ∈ Finset.range (n+1), -(maEta 0 [-1,-1,-1] (n-i))*t i, ?_⟩
  rw [maHeadSum, maHeadSum]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have ew : maW 0 = 24 := by decide +kernel
  have ef : maF (maG maGid 0) i = 0 := rfl
  rw [ew,ef]
  unfold maDen
  linear_combination -576 * maEta 0 [-1,-1,-1] (n-i) * ht i

def maM23Fusion : List ℕ := [0, 1, 3, 6, 8, 9, 11, 12, 13, 15, 15, 18, 19, 20, 21, 24, 25]
def maCycles : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 4, 4, 4, 4], [1, 1, 1, 1, 2, 2, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [1, 1, 1, 1, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 6, 6], [6, 6, 6, 6], [1, 1, 1, 7, 7, 7], [1, 1, 1, 7, 7, 7], [1, 1, 2, 4, 8, 8], [2, 2, 10, 10], [1, 1, 11, 11], [2, 4, 6, 12], [12, 12], [1, 2, 7, 14], [1, 2, 7, 14], [1, 3, 5, 15], [1, 3, 5, 15], [3, 21], [3, 21], [1, 23], [1, 23]]
def maFixed (j : ℕ) := (maG maCycles j).count 1
def claim_25 : Prop := ((List.range 26).all (fun j =>
  decide (maW j = maFixed j ∧ (maW j = 0 ↔ j ∉ maM23Fusion) ∧
    maG maH j = ((maG maCycles j).head?.getD 0) ∧
    maG maH j ∣ Nat.gcd (maG maOrders j) 12 ∧ (maG maH j = 1 ↔ j ∈ maM23Fusion)))) = true
theorem prove_claim_25 : claim_25 := by unfold claim_25; decide +kernel

def maM12to24 : List ℕ := [0, 2, 1, 3, 4, 6, 6, 8, 10, 9, 13, 13, 14, 15, 15]
def maM12 : List mRow := [
  [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0],
  [22, 0, -2, 0, 6, 0, 4, 0, -2, 0, -2, 0, 6, 0, 2, 0, -2, 0, 0, 0, -2, 0, 2, 0, -2, 0, 0, 0, 0, 0],
  [22, 0, -2, 0, 6, 0, 4, 0, -2, 0, 6, 0, -2, 0, 2, 0, -2, 0, 0, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0],
  [32, 0, 8, 0, 0, 0, -4, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, -1, 1, -1, -1],
  [32, 0, 8, 0, 0, 0, -4, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, -1, -1, -1, 1],
  [90, 0, 10, 0, -6, 0, 0, 0, 6, 0, 2, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, -2, 0, 0, 0, 2, 0, 2, 0],
  [108, 0, 12, 0, 12, 0, 0, 0, 0, 0, 4, 0, 4, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, -2, 0],
  [110, 0, -10, 0, 14, 0, 2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0],
  [110, 0, -10, 0, -2, 0, 2, 0, 2, 0, 6, 0, -2, 0, 0, 0, 2, 0, -2, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  [110, 0, -10, 0, -2, 0, 2, 0, 2, 0, -2, 0, 6, 0, 0, 0, 2, 0, -2, 0, 2, 0, -2, 0, 0, 0, 0, 0, 0, 0],
  [132, 0, 12, 0, 4, 0, 6, 0, 0, 0, -4, 0, -4, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
  [198, 0, -2, 0, 6, 0, 0, 0, 6, 0, -2, 0, -2, 0, -2, 0, -2, 0, 0, 0, 2, 0, 2, 0, -2, 0, 0, 0, 0, 0],
  [240, 0, 0, 0, -16, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0],
  [288, 0, 8, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 2, 0],
  [352, 0, -8, 0, 0, 0, -8, 0, -2, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]]
def claim_21 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ a : Fin 15 → ℕ, ∀ j : Fin 15,
  (4 * maHead n (maG maM12to24 j.val) = maDen *
    ∑ i : Fin 15, (a i:ℤ) * maG (maG maM12 i.val) (2*j.val)) ∧
  (∑ i : Fin 15, (a i:ℤ) * maG (maG maM12 i.val) (2*j.val+1)) = 0



noncomputable def maDenom (A : MxM) (w : ℂ) : ℂ := A.c*w+A.d
noncomputable def maFr (A : MxM) (w : ℂ) : ℂ := (A.a*w+A.b)/maDenom A w
noncomputable def maQe (w : ℂ) := Complex.exp (2*Real.pi*Complex.I*w)
noncomputable def maSum (v : ℕ → ℂ) (N : ℕ) (w : ℂ) :=
  ∑' i : ℕ, v i * maQe (w*(i:ℂ)/N)
def maSub (G : MxM → Prop) : Prop :=
  G mxId ∧ (∀ A, G A → mxSL A) ∧ (∀ A B, G A → G B → G (mxComp A (mxInv B)))
def maMod (G : MxM → Prop) (k : ℚ) (mu : MxM → ℂ) (N : ℕ) (v : ℕ → ℂ) : Prop :=
  (∀ w : ℂ, 0 < w.im → Summable (fun i : ℕ => v i * maQe (w*(i:ℂ)/N))) ∧
  DifferentiableOn ℂ (maSum v N) {w | 0 < w.im} ∧
  (∀ A, G A → ∀ w : ℂ, 0 < w.im →
    maSum v N (maFr A w) = (maDenom A w)^(k:ℂ) * mu A * maSum v N w) ∧
  ∀ A, mxSL A → ∃ B Y : ℝ, 0 < Y ∧ ∀ w : ℂ, Y < w.im →
    ‖maSum v N (maFr A w) / (maDenom A w)^(k:ℂ)‖ ≤ B
def maFiniteMu (G : MxM → Prop) (mu : MxM → ℂ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ A, G A → (mu A)^m = 1
noncomputable def maIndex (G : MxM → Prop) := Nat.card ↥(mxQuot G mxSL)
def maCongKer (G : MxM → Prop) (mu : MxM → ℂ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ A : MxM, mxSL A →
    (d:ℤ) ∣ A.a-1 → (d:ℤ) ∣ A.b → (d:ℤ) ∣ A.c → (d:ℤ) ∣ A.d-1 → G A ∧ mu A = 1
def maIntegral (x : ℚ) := ∃ a : ℤ, x = a
def maCg (x y : ℚ) (m : ℕ) := ∃ a : ℤ, x - y = (m:ℚ) * a
def maL3 (P : ℕ → ℕ → Prop) : Prop := ∀ (G : MxM → Prop) (mu : MxM → ℂ)
    (k : ℚ) (N : ℕ) (f g : ℕ → ℚ), maSub G → 0 < maIndex G → maFiniteMu G mu → 0 < N →
    maMod G k mu N (fun i => f i) → maMod G k mu N (fun i => g i) →
    let first := fun i : ℕ => (i:ℚ)/N ≤ k * maIndex G / 12
    ((∀ i, maIntegral (f i) ∧ maIntegral (g i)) → ∀ n : ℕ, 0 < n →
      (∀ i, first i → maCg (f i) (g i) n) → ∀ p : ℕ, P p n → ∀ i, maCg (f i) (g i) p) ∧
    (maIntegral k → maCongKer G mu → (∀ i, first i → maIntegral (f i)) →
      ∀ i, maIntegral (f i))
/- Lemma 3(a) has an unbound p in the conclusion.
On p13 the first quantifier for this p is any prime dividing n. -/
def claim_9 : Prop := maL3 (fun p n => p.Prime ∧ p ∣ n)
def maL3Free : Prop := maL3 (fun p _ => p.Prime)
noncomputable def maMu (j : ℕ) (A : MxM) := maQe ((A.c:ℂ)*A.d /
    ((maG maOrders j:ℕ)*(maG maH j:ℕ)))
def claim_53 : Prop :=
  (∀ (G : MxM → Prop) (mu : MxM → ℂ) (k : ℤ) (f g : ℕ → ℂ),
    maSub G → 0 < maIndex G → maFiniteMu G mu →
    maMod G k mu 1 f → maMod G k mu 1 g →
    (∀ i : ℕ, 12 * (i:ℤ) ≤ k*maIndex G → f i = g i) → f = g) ∧
  ∀ (j : Fin 26) (f g : ℕ → ℂ),
    maMod (mxGamma (maG maOrders j.val:ℕ)) 2 (maMu j.val) 1 f →
    maMod (mxGamma (maG maOrders j.val:ℕ)) 2 (maMu j.val) 1 g →
    (∀ i : ℕ, i ≤ 5 → f i = g i) → f = g
def claim_26 : Prop := ∀ d : ℕ, 1 < d →
  (∀ n, (maDil d n - maE2 n) = (if n = 0 then (d:ℤ)-1 else maDil d n - maE2 n)) ∧
  maMod (mxGamma d) 2 (fun _ => 1) 1 (fun n => ((maDil d n - maE2 n):ℂ)/((d:ℂ)-1))
theorem refute_claim_26 : ¬ claim_26 := by
  intro h
  have e := (h 2 (by decide)).1 0
  revert e
  decide +kernel
def claim_23 : Prop := ∀ a b c d : ℝ, a*d-b*c=1 →
  (∀ l r : ℤ, ∃ m n : ℤ, (l:ℝ)*a+r*c=m ∧ (l:ℝ)*b+r*d=n) →
    (∃ m : ℤ, a=m) ∧ (∃ m : ℤ, b=m) ∧ (∃ m : ℤ, c=m) ∧ (∃ m : ℤ, d=m)
theorem prove_claim_23 : claim_23 := by
  intro a b c d _ h
  obtain ⟨m,n,e,f⟩ := h 1 0
  obtain ⟨u,v,g,k⟩ := h 0 1
  refine ⟨⟨m,?_⟩,⟨n,?_⟩,⟨u,?_⟩,⟨v,?_⟩⟩
  · simpa using e
  · simpa using f
  · simpa using g
  · simpa using k

noncomputable def maFQ (j n : ℕ) : ℂ := (maF (maG maGid j) n:ℂ) / maScale
noncomputable def maTheta (i : ℕ) (w z : ℂ) : ℂ :=
  ∑' r : ℤ, let u := (r:ℂ) + (if i = 1 ∨ i = 2 then 1/2 else 0)
            (if i = 1 then -Complex.I * (-1:ℂ)^r else if i = 4 then (-1:ℂ)^r else 1) *
              maQe (w*u^2/2+u*z)
noncomputable def maJac (j : ℕ) (w z : ℂ) : ℂ :=
  (maW j:ℂ)/12 * (4 * (∑ i ∈ Finset.Icc 2 4, (maTheta i w z / maTheta i w 0)^2)) +
  maSum (maFQ j) 1 w * (-(maTheta 1 w z)^2/(mxEta w)^6)
def maJacobi (j : ℕ) (tr : ℂ) : Prop :=
  DifferentiableOn ℂ (fun x : ℂ × ℂ => maJac j x.1 x.2) {x | 0 < x.1.im} ∧
  (∀ w z : ℂ, 0 < w.im → ∀ A, mxGamma (maG maOrders j:ℕ) A →
    maJac j (maFr A w) (z / maDenom A w) = maMu j A *
      maQe (A.c*z^2/maDenom A w) * maJac j w z) ∧
  (∀ w z : ℂ, 0 < w.im → ∀ l r : ℤ, maJac j w (z + l*w + r) =
      maQe (tr*((l:ℂ)^2*w+2*l*z)) * maJac j w z) ∧
  ∃ a : ℕ → ℤ → ℂ, ∀ w z : ℂ, 0 < w.im → HasSum (fun p : ℕ × ℤ =>
    a p.1 p.2 * maQe (p.1*w+p.2*z)) (maJac j w z)
def claim_6 : Prop := ∀ j : Fin 26, maJacobi j.val (-Complex.I) ∧
  maMod (mxGamma (maG maOrders j.val:ℕ)) 2 (maMu j.val) 1 (maFQ j.val)
def maUsualJacobi := ∀ j : Fin 26, maJacobi j.val (-1) ∧
  maMod (mxGamma (maG maOrders j.val:ℕ)) 2 (maMu j.val) 1 (maFQ j.val)


/- Multiplicities are real because the 5 paired columns have
equal head values. maMult is the real part of the ordinary inner product. -/
def maDisc : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,7,7,1,1,1,1,1,7,7,15,15,7,7,23,23]
noncomputable def maVal (v : mRow) (j : ℕ) : ℂ :=
  (((maG v (2*j) : ℤ) : ℂ) +
   ((maG v (2*j+1) : ℤ) : ℂ) * Complex.I * Real.sqrt (maG maDisc j:ℕ)) / 2
def claim_64 : Prop := ∀ j : Fin 26, ∀ k : ℕ, 0 < k →
  ∃ z : ℂ, mxLim 1 (mxTail k (maG maOrders j.val) (maG maH j.val)) z ∧
    (maHr k j.val : ℂ) = 4 * (Real.pi:ℂ) / Real.sqrt (mxKR k) * z
/- Table 2. Final row represented exactly by (10a,b). The upper bound
which uses this row is asserted for every k by (4.57). -/
def maAB : List (ℕ × ℕ) :=
  [(30,6),(57,6),(21,9),(46,7),(23,12),(29,11),(21,8),(51,14),(68,8),
    (29,9),(15,18),(75,9),(22,10),(35,14),(26,11),(15,15),(58,23),(17,12),
    (29,12),(87,18),(82,13)]
def maT2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1,24,244823040,1),(1,8,21504,3),(2,0,7680,3),(1,6,1080,4),
   (3,0,504,4),(2,0,384,6),(1,4,128,6),(4,0,96,6),(1,4,60,6),
   (1,2,24,12),(6,0,24,12),(1,3,42,8),(1,2,16,12),(2,0,20,18),
   (1,2,11,12),(2,0,12,24),(12,0,12,24),(1,1,14,24),(1,1,15,24),
   (3,0,21,32),(1,1,23,24)]
def maT2Body : Prop := ((List.range 26).all fun j => decide (
  maG maT2 (maG maGid j) =
    ((maG maCycles j).head?.getD 0, maFixed j, maG maCenters j, maInd (maG maOrders j)))) = true
theorem maBody : maT2Body := by unfold maT2Body; decide +kernel
noncomputable def maCoef (j : ℕ) :=
  let ab := maG maAB (maG maGid j)
  (ab.1:ℝ) / 10 * 10^ab.2
noncomputable def maWeight (k : ℕ) := maK k ^ (23/7:ℝ)
noncomputable def maBig (j k : ℕ) : ℝ :=
  let n : ℝ := (maG maOrders j:ℕ)
  4 / (maK k * Real.sqrt n) * Real.exp (Real.pi*maK k/(2*n)) +
    Real.sqrt 8 * Real.pi * Real.exp (Real.pi*maK k/(4*n)) + maCoef j * maWeight k
def maTableEstimate : Prop := ∀ j : Fin 26, ∀ k : ℕ, 150 ≤ k → |maHr k j.val| < maBig j.val k
def claim_5 : Prop := maT2Body ∧ maTableEstimate
def claim_90 : Prop := (∀ k : ℕ, 150 ≤ k →
    4 / maK k * Real.exp (Real.pi*maK k/2) -
    (4*Real.pi/Real.sqrt 2) * Real.exp (Real.pi*maK k/4) -
      25000 * maWeight k < maHr k 0) ∧ maTableEstimate
noncomputable def maRatioTerm (k j : ℕ) := |maHr k j| / (maG maCenters j:ℕ)
def maDominates (k : ℕ) :=
  (∑ j ∈ Finset.Icc 1 25, maRatioTerm k j) < maHr k 0 / 244823040
def claim_91 : Prop := ∀ k : ℕ, 390 ≤ k →
  (∀ j : Fin 26, j.val ≠ 0 →
    (if j.val = 17 then 1.3 else 160000) * maRatioTerm k j.val < maHr k 0 / 244823040) ∧
    maDominates k ∧ ∀ i, 0 < maMult k i
def claim_92 : Prop :=
    Nonempty (↥(mxQuot (mxConjLower 24 12) (mxTwist 24 12)) ≃ Fin 12) ∧
    ∀ k : ℕ, 100 < k → ∃ z, mxLim 1 (mxZTerm k 12 12) z ∧
      ‖z‖ ≤ mxEuler (24*12) * mxT3 (1-8*(k:ℝ)) 24 12 *
        (1+2.13*|1-8*(k:ℝ)|^(1/8:ℝ)*Real.log |1-8*(k:ℝ)|)/12



/- R_p modulo p^e equals the cyclotomic integer ring modulo p^e.
Use compatible lifts at every precision for equalities of spans in R_p
itself. Members are sums of integral multiples of powers of zeta_N.
These sums are algebraic integers, which is recorded explicitly. -/
def maCyclo (N : ℕ) (v : ℂ) : Prop := IsIntegral ℤ v ∧
  ∃ u : Fin N → ℤ, v = ∑ j : Fin N, (u j:ℂ) * Complex.exp
    (2*Real.pi*Complex.I*j.val/N)
def maVDiv (N p e : ℕ) (v : ℂ) : Prop := ∃ w : ℂ, maCyclo N w ∧ v = (p:ℂ)^e * w
def maCompatible {m : ℕ} (N p : ℕ) (v : ℕ → Fin m → ℂ) : Prop :=
  ∀ k j, maCyclo N (v k j) ∧ maVDiv N p k (v (k+1) j - v k j)
def maOrth {l : ℕ} (p e : ℕ) (J : Fin l → ℕ) (v : Fin l → ℂ) : Prop :=
  ∀ i : Fin 26, maVDiv 244823040 p e
    (∑ j : Fin l, v j * maVal (maG maAtlas i.val) (J j))
def maSpan {l r : ℕ} (p e : ℕ) (J : Fin l → ℕ) (B : Fin r → Fin l → ℤ) : Prop :=
  (∀ w, maOrth p e J (fun j => B w j)) ∧
  ∀ x : ℕ → Fin l → ℂ, maCompatible 244823040 p x → maOrth p e J (x e) →
    ∃ y : ℕ → Fin r → ℂ, maCompatible 244823040 p y ∧
      ∀ k j, maVDiv 244823040 p k (x k j - ∑ i, y k i * (B i j : ℂ))
theorem maNoVDiv (p e n : ℕ) (hp : 0 < p) (hn : ¬ p^e ∣ n)
    (h : maVDiv 244823040 p e n) : False := by
  obtain ⟨w,⟨hw,_⟩,h⟩ := h
  have he : ((n / (p:ℚ)^e:ℚ) : ℂ) = w := by
    push_cast
    exact (div_eq_iff (pow_ne_zero e (by exact_mod_cast hp.ne' : (p:ℂ) ≠ 0))).mpr (h.trans (mul_comm _ _))
  rw [← he] at hw
  have hi : IsIntegral ℤ ((n:ℚ)/(p:ℚ)^e) := isIntegral_ratCast_iff.mp hw
  letI : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have ht' : (t:ℚ) = n / (p:ℚ)^e := by simpa using ht
  have hq : (n:ℚ) = (p:ℚ)^e * t := ((div_eq_iff (by positivity)).mp ht'.symm).trans (mul_comm _ _)
  have hz : (n:ℤ) = (p:ℤ)^e * t := by exact_mod_cast hq
  apply hn
  exact_mod_cast (show (p:ℤ)^e ∣ (n:ℤ) from ⟨t,hz⟩)
def maIrrep {G : Type} [Group G] {d : ℕ}
    (f : G →* Matrix (Fin d) (Fin d) ℂ) :=
  0 < d ∧ ∀ V : Submodule ℂ (Fin d → ℂ),
    (∀ g x, x ∈ V → (f g).mulVec x ∈ V) → V = ⊥ ∨ V = ⊤
def maIrChar {G : Type} [Group G] (χ : G → ℂ) :=
  ∃ d, ∃ f : G →* Matrix (Fin d) (Fin d) ℂ, maIrrep f ∧ ∀ g, χ g = (f g).trace
def claim_52 : Prop := ∀ (G : Type) [Group G] [Fintype G] (d : ℕ)
  (f : G →* Matrix (Fin d) (Fin d) ℂ) (χ : G → ℤ), (∀ g, (χ g:ℂ) = (f g).trace) →
  ∀ (p e : ℕ) (g : G), Nat.Prime p → orderOf g = p^e → (p:ℤ) ∣ χ g - χ 1
def maIsPP {G : Type} [Group G] (p : ℕ) (g h : G) : Prop :=
  ∃ a b : G, a*b = h ∧ a*b = b*a ∧ IsConj g a ∧
    Nat.Coprime (orderOf a) p ∧ ∃ e : ℕ, orderOf b = p^e
def maThompson {G : Type} [Group G] [Fintype G] (c : G → ℤ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ Fintype.card G → ∀ g : G, Nat.Coprime (orderOf g) p →
    let ord := Nat.card {x : G // x*g = g*x}
    p ∣ ord → ∀ (l : ℕ) (J : Fin l → G),
    (∀ j, maIsPP p g (J j)) →
    (∀ x, maIsPP p g x → ∃! j, IsConj x (J j)) →
    let e := ord.factorization p
    ∀ v : Fin l → ℂ, (∀ j, maCyclo (Fintype.card G) (v j)) →
      (∀ χ : G → ℂ, maIrChar χ → maVDiv (Fintype.card G) p e (∑ i, v i * χ (J i))) →
      maVDiv (Fintype.card G) p e (∑ i, v i * c (J i))
def claim_8 : Prop := ∀ (G : Type) [Group G] [Fintype G] (c : G → ℤ),
  (∀ g h, IsConj g h → c g = c h) → maThompson c →
    ∃ k : ℕ, ∃ χ : Fin k → G → ℂ, ∃ a : Fin k → ℤ,
      (∀ j, maIrChar (χ j)) ∧ ∀ g, (c g : ℂ) = ∑ j, (a j:ℂ)* χ j g


def maCong (m k : ℤ) := m * maDen ∣ k
def maFCg (m k : ℤ) := m * maScale ∣ k
def maE22 (n : ℕ) := maEs 1 2 maScale n
def maE23 (n : ℕ) := maEs 1 3 (maScale / 2) n

def claim_56 : Prop :=
  (∀ i : Fin 26, maVDiv 244823040 3 1 (maVal (maG maAtlas i.val) 1 -
    maVal (maG maAtlas i.val) 9)) ∧
  (∀ n, maCong 3 (maHead n 1 - maHead n 9)) ∧
  (∀ n, maFCg 3 (maF 1 n - 4*maF 9 n)) ∧
  maMod (mxGamma 6) 2 (fun _ => 1) 1 (fun n => maFQ 1 n - 4*maFQ 9 n)
def claim_57 : Prop :=
  maSpan 3 1 ![8,20,21] ![![0,1,-1],![1,-1,0]] ∧
  (∀ n, maHead n 20 = maHead n 21) ∧
  (∀ n, maCong 5 (maHead n 8 - maHead n 20)) ∧
  (∀ n, maFCg 3 (maF 8 n - 4*maF 18 n)) ∧
  (∀ n, maFQ 20 n = maFQ 21 n) ∧
  maMod (mxGamma 15) 2 (fun _ => 1) 1 (fun n => maFQ 8 n - 4*maFQ 20 n)
theorem refute_claim_57 : ¬ claim_57 := by
  intro h
  have e := h.2.2.1 2
  unfold maCong at e
  revert e
  decide +kernel
def claim_58 : Prop :=
  let A := ∀ n, ∀ j ∈ ([11,12] : List ℕ), ∀ l ∈ ([22,23] : List ℕ),
     maCong 3 (maHead n j - maHead n l)
  let B := ∀ n, maFCg 3 (4*maF 11 n - maF 19 n - 2*maE23 n)
  A ∧ (A ↔ B) ∧ maInd 63 / 6 = 16

def claim_59 : Prop :=
  let A := ∀ n, maCong 2 (maHead n 3 - maHead n 9) ∧
    maCong 8 (maHead n 3 + maHead n 9 - 2*maHead n 16)
  let B := ∀ n, maFCg 2 (maF 3 n - maF 9 n) ∧
    maFCg 8 (maF 3 n + 9*maF 9 n - 2*maF 15 n + 2*maE22 n)
  maSpan 2 3 ![3,9,16] ![![2,-2,0],![1,1,1]] ∧ A ∧ (A ↔ B) ∧ maInd 6/6 = 2 ∧ maInd 24/6 = 8
def claim_60 : Prop :=
  let A := ∀ n, maCong 3 (maHead n 0 - maHead n 4) ∧
    maCong 27 (maHead n 3 - 3*maHead n 4 + 2*maHead n 0)
  let B := ∀ n, maFCg 3 (maF 4 n - 2*maE23 n) ∧
    maFCg 27 (4*maF 3 n - 12*maF 4 n - 9*maE23 n)
  maSpan 3 3 ![0,3,4] ![![1,1,1],![0,9,3],![0,0,9]] ∧ A ∧ (A ↔ B)
def ma2H (n : ℕ) :=
  let h := maHead n
  maCong 2 (h 7-h 13) ∧ maCong 4 (h 6-2*h 13+h 7) ∧
  maCong 8 (h 5-h 6-2*h 7+2*h 13) ∧
  maCong 16 (h 2-3*h 5-4*h 6-2*h 7-8*h 13) ∧
  maCong 64 (h 1+h 2-4*h 5-6*h 6+8*h 13) ∧
  maCong 1024 (h 0-7*h 1+6*h 2-8*h 5-24*h 6-32*h 7+64*h 13)
def ma2F (n : ℕ) :=
  let f := fun j => maF j n
  maFCg 4 (2*f 7-2*f 12-maE22 n) ∧ maFCg 4 (f 6-2*f 12+f 7) ∧
  maFCg 8 (f 5-f 6-2*f 7+2*f 12) ∧
  maFCg 16 (f 2-3*f 5-4*f 6-2*f 7-8*f 12-8*maE22 n) ∧
  maFCg 64 (f 1+f 2-4*f 5-6*f 6+8*f 12) ∧
  maFCg 1024 (7*f 1-6*f 2+8*f 5+24*f 6+32*f 7-64*f 12)
def claim_61 : Prop :=
  maSpan 2 10 ![0,1,2,5,6,7,13] ![![1,1,1,1,1,1,1],![-22,-6,2,2,-2,2,0],
    ![44,12,28,4,4,0,0],![-24,8,24,8,0,0,0],![-208,-16,16,0,0,0,0],![448,64,0,0,0,0,0]] ∧
  (∀ n, ma2H n) ∧ ((∀ n, ma2H n) ↔ (∀ n, ma2F n)) ∧
  maMod (mxGamma 16) 2 (fun _ => 1) 1 (fun n => (maE22 n : ℂ) / maScale) ∧
  ∀ j ∈ ([0,1,2,5,6,7,13] : List ℕ), maMod (mxGamma 16) 2 (fun _ => 1) 1 (maFQ j)

theorem maOneVal (j : ℕ) (h : j < 26) : maVal (maG maAtlas 0) j = 1 := by
  have u : ∀ i : Fin 26, maG (maG maAtlas 0) (2*i.val) = 2 ∧
      maG (maG maAtlas 0) (2*i.val+1) = 0 := by decide +kernel
  obtain ⟨a,b⟩ := u ⟨j,h⟩
  change maG (maG maAtlas 0) (2*j) = 2 at a
  change maG (maG maAtlas 0) (2*j+1) = 0 at b
  unfold maVal
  rw [a,b]
  norm_num
theorem maNoOnes {l r : ℕ} {p e : ℕ} {J : Fin l → ℕ} {B : Fin r → Fin l → ℤ}
    (w : Fin r) (hp : 0 < p) (hn : ¬ p^e ∣ l) (hj : ∀ j, J j < 26)
    (hb : ∀ j, B w j = 1) (hs : maSpan p e J B) : False := by
  have h := hs.1 w 0
  have hu : ∀ j, maVal (maG maAtlas 0) (J j) = 1 := fun j => maOneVal _ (hj j)
  simp only [hb, Fin.val_zero, hu] at h
  apply maNoVDiv p e l hp hn
  simpa [hu] using h
theorem refute_claim_59 : ¬ claim_59 := by
  intro h
  exact maNoOnes (B := ![![2,-2,0],![1,1,1]]) (J := ![3,9,16]) (p:=2) (e:=3)
    1 (by decide) (by decide) (by decide) (by decide) h.1
theorem refute_claim_60 : ¬ claim_60 := by
  intro h
  exact maNoOnes (B := ![![1,1,1],![0,9,3],![0,0,9]]) (J := ![0,3,4]) (p:=3) (e:=3)
    0 (by decide) (by decide) (by decide) (by decide) h.1
theorem refute_claim_61 : ¬ claim_61 := by
  intro h
  exact maNoOnes (B := ![![1,1,1,1,1,1,1],![-22,-6,2,2,-2,2,0],![44,12,28,4,4,0,0],
    ![-24,8,24,8,0,0,0],![-208,-16,16,0,0,0,0],![448,64,0,0,0,0,0]])
    (J := ![0,1,2,5,6,7,13]) (p:=2) (e:=10)
    0 (by decide) (by decide) (by decide) (by decide) h.1


/- (2.11) theta factors, with coefficients indexed by powers of q^(1/2). -/
def maThetaC (sgn : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 1 else if n.sqrt ^ 2 = n then 2*sgn^n.sqrt else 0
def maConv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((List.range (n+1)).map fun j => a j * b (n-j)).sum
def maT34 := maConv (maThetaC 1) (maThetaC (-1))
def maFourth (a : ℕ → ℤ) := maConv (maConv a a) (maConv a a)
def maTF (n : ℕ) := maFourth (maThetaC 1) n + maFourth (maThetaC (-1)) n
def maDelta (n : ℕ) : ℤ := if n = 0 then 1 else 0
def claim_54 : Prop :=
  (∀ i, (3:ℤ) ∣ maTF i - maDelta i) ∧
  (∀ i, (4:ℤ) ∣ maT34 i - maDelta i) ∧
  (∀ i, (12:ℤ) ∣ maTF i - 2*maDelta i) ∧
  (∀ i, i % 2 = 1 → maTF i = 0 ∧ maT34 i = 0) ∧
  ∀ j : Fin 26, ∀ n : ℕ,
    (0 < n → (12:ℤ) ∣ maW j.val * (maTF (2*n) - 3*maT34 (2*n))) ∧
    (12*maScale ∣ 12*maF (maG maGid j.val) n -
      maScale*maW j.val * (maTF (2*n) - 3*maConv maT34 maT34 (2*n))) ∧
    (0 < n → maScale ∣ maF (maG maGid j.val) n) ∧
    (24*maScale ∣ maW j.val*maScale*maBase n-24*maF (maG maGid j.val) n) ∧
    maDen ∣ maHead n j.val
theorem refute_claim_54 : ¬ claim_54 := by
  intro h
  have he := h.1 0
  revert he
  decide +kernel

/- Theorem C's consequence is restriction in stages. A signed trace is
the difference of characters of two actual representations. Prove for all
embeddings, hence for the given embedding of M24 through any intermediate
group, retaining the class functions of the paper. -/
def maResChar {G K : Type} [Group G] [Group K] (e : G →* K) (v : G → ℂ) : Prop :=
  ∃ d r : ℕ, ∃ U : K →* Matrix (Fin d) (Fin d) ℂ, ∃ V : K →* Matrix (Fin r) (Fin r) ℂ,
    ∀ g, v g = (U (e g)).trace - (V (e g)).trace
noncomputable def maPaperV (j : ℕ) (n : Option ℕ) : ℂ :=
  match n with
  | none => (maW j:ℂ)-4
  | some k => (maHr k j:ℂ)
def claim_22 : Prop :=
  ∀ (G H K : Type) [Group G] [Group H] [Group K] [Fintype G] [Fintype H] [Fintype K]
    (f : G →* H) (g : H →* K), Function.Injective f → Function.Injective g →
    ∀ j : G → Fin 26,
      (∀ n, maResChar (g.comp f) (fun x => maPaperV (j x).val n)) →
      ∀ n, maResChar f (fun x => maPaperV (j x).val n)
theorem prove_claim_22 : claim_22 := by
  intro G H K _ _ _ _ _ _ f g _ _ j h n
  obtain ⟨d,r,U,V,hv⟩ := h n
  exact ⟨d,r,U.comp g,V.comp g,hv⟩

/- Order nine: in CTblLib, positions 55,57,59 of 2.Co1, in ATLAS
class order 9A,9B,9C, have natural character -3,0,3. The other three
preimages have order 18. The two distinct genera and their common Witten
index are the input on p33, from GHV Table 1 rows with 3240 and 1080
symmetries. Compare class functions on the three order-9 classes. -/
def maNine : Fin 3 → ℤ := ![-3,0,3]
def maNineFits (f : Fin 3 → ℂ → ℂ → ℂ) (a b : ℂ → ℂ → ℂ) :=
  ∃ i j : Fin 3, maNine i = 3 ∧ maNine j = 3 ∧ f i = a ∧ f j = b
def claim_125 : Prop :=
  (∀ i : Fin 3, maNine i = 3 ↔ i = 2) ∧
  (∀ a b : ℂ → ℂ → ℂ, a ≠ b → ∀ f, ¬ maNineFits f a b) ∧
  (∀ k : ℕ, k < 32 → maG maSmallDimensions k < 276 → k = 0 ∨ k = 20) ∧
  (∀ m ∈ maC0.drop 20 ++ maSpin.drop 12, 276 ≤ m) ∧
  (∀ u v : ℤ, (∀ j : Fin 26, u + v * maW j.val = maW j.val) → u = 0 ∧ v = 1)
theorem prove_claim_125 : claim_125 := by
  have e : ∀ i : Fin 3, maNine i = 3 ↔ i = 2 := by decide
  refine ⟨e,?_,?_,?_,?_⟩
  · rintro a b hn f ⟨i,j,hi,hj,ha,hb⟩
    rw [(e i).mp hi] at ha
    rw [(e j).mp hj] at hb
    exact hn (ha.symm.trans hb)
  · intro k hk
    have he : ∀ i : Fin 32, maG maSmallDimensions i.val < 276 → i.val = 0 ∨ i.val = 20 := by
      decide +kernel
    exact he ⟨k,hk⟩
  · have he : ((maC0.drop 20 ++ maSpin.drop 12).all (fun m => decide (276 ≤ m))) = true := by
      decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using he
  · intro u v h
    have e0 := h 0
    have e1 := h 2
    change u + v*24 = 24 at e0
    change u + v*0 = 0 at e1
    omega

/- The right-moving Witten indices in (6.1) are -2,1,0 on the
vacuum, the short massless character and the long character. Coefficients
below are those of the left-moving series. Right-moving long terms drop. -/
def maRR (a b x : ℤ) (F Ft G Gt H : ℤ) (r s t : ℤ) : ℤ × ℤ × ℤ :=
  (x*r + b*x*s + Ft*t, a*x*s + b*x*r + Gt*t, F*r+G*s+H*t)
def maRRLeftMoving : Prop :=
  (∀ h e : ℕ, ∀ F Ft G Gt H : ℕ → ℕ, ∀ i : ℕ,
    maRR h e (maDelta i) (F i) (Ft i) (G i) (Gt i) (H i) (-2) 1 0 =
      (((e:ℤ)-2)*maDelta i, ((h:ℤ)-2*e)*maDelta i, (G i:ℤ)-2*F i)) ∧
  (∀ F G : ℕ → ℕ, (∀ n, F n = 0) → ∀ n, 0 ≤ (G n:ℤ)-2*F n) ∧
  (∀ F G : ℕ → Fin 26 → ℕ, (∀ n j, F n j = 0) → ∀ n j, 0 ≤ (G n j:ℤ)-2*F n j)

theorem maRRLeftMovingEvidence : maRRLeftMoving := by
  refine ⟨?_,?_,?_⟩
  · intro h e F Ft G Gt H i
    simp only [maRR,Prod.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  · intro F G h n
    simp [h]
  · intro F G h n j
    simp [h]


/- Last paragraph of p35: the covariance hypothesis is the orbifold
law in the preceding sentence; the Laurent expansions come from traces.
The normalisation of each McKay-Thompson series uses a common q^(1/N)
power and an integral shift of exponents. -/
def maPhase (f g : ℂ → ℂ) (A : MxM) :=
  ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ w : ℂ, 0 < w.im → f (maFr A w) = t * g w
def maExpansion (v : ℕ → ℂ) (N r : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → HasSum
   (fun n : ℕ => v n * maQe (z*((n:ℂ)-r)/N)) (f z)
/- Conditional consequence only. The full passage on p35, including
the underlying covariance of the twisted traces, is skipped. This
definition does not count as a formalised source result. -/
def maOnlyGivenCovariance : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : G → G → Prop) (Z : G → G → ℂ → ℂ) (N r : ℕ) (χ : G → ℕ → ℂ),
  0 < N → (∀ h, V 1 h) → (∀ g h, V g h → g*h=h*g) →
  (∀ g h : G, V g h → ∀ A, mxSL A →
    V (g^A.a * h^A.c) (g^A.b * h^A.d) ∧
    maPhase (Z g h) (Z (g^A.a * h^A.c) (g^A.b * h^A.d)) A) →
  (∀ g h, V g h → DifferentiableOn ℂ (Z g h) {z | 0 < z.im} ∧
    ∃ v, maExpansion v N r (Z g h)) →
  (∀ h, maExpansion (χ h) N r (Z 1 h)) →
  (∀ n, ∃ d : ℕ, ∃ R : G →* Matrix (Fin d) (Fin d) ℂ,
    ∀ x : G, χ x n = (R x).trace) →
  (∀ g h, V g h → ∀ A, mxSL A →
    let L := (Nat.lcm (orderOf g) (orderOf h) : ℤ)
    L ∣ A.a-1 → L ∣ A.b → L ∣ A.c → L ∣ A.d-1 → maPhase (Z g h) (Z g h) A) ∧
  ∀ h : G, ∀ A, mxGamma (orderOf h) A →
    IsCoprime A.d (orderOf h:ℤ) ∧
    (∀ n, ∃ σ : ℂ ≃+* ℂ, σ (χ h n) = χ (h^A.d) n) ∧
    maPhase (Z 1 h) (Z 1 (h^A.d)) A ∧
    ((∀ n, ∃ a : ℤ, χ h n = a) →
      (∀ w : ℂ, 0 < w.im → Z 1 (h^A.d) w = Z 1 h w) ∧ maPhase (Z 1 h) (Z 1 h) A)


/- CTblLib p-prime-part maps. Column j in row p is the class
of g^(a p^k) for g in class j, order p^k m and a p^k = 1 modulo m.
The projection is calculated from the ATLAS power maps. -/
def maProjs : List (ℕ × List ℕ) := [  (2,[0, 0, 0, 3, 4, 0, 0, 0, 8, 3, 4, 11, 12, 0, 8, 15, 3, 4, 11, 12, 20, 21, 22, 23, 24, 25]),
  (3,[0, 1, 2, 0, 0, 5, 6, 7, 8, 1, 2, 11, 12, 13, 14, 15, 5, 7, 18, 19, 8, 8, 11, 12, 24, 25]),
  (5,[0, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 2, 15, 16, 17, 18, 19, 3, 3, 22, 23, 24, 25]),
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 0, 13, 14, 15, 16, 17, 1, 1, 20, 21, 4, 4, 24, 25]),
  (11,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]),
  (23,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 0, 0])]
def maPG : List (ℕ × ℕ × ℕ × List ℕ) := maProjs.flatMap fun u =>
  ((List.range 26).filter (fun j => decide (maG maOrders j % u.1 ≠ 0 ∧
    maG maCenters j % u.1 = 0))).map fun j =>
    (u.1, j, ((List.range 11).filter (fun k =>
        decide (maG maCenters j % (u.1^(k+1)) = 0))).length,
     (List.range 26).filter fun i => decide (maG u.2 i = j))
def maTab3 : List (ℕ × ℕ × ℕ × List ℕ) :=
  [(2,0,10,[0,1,2,5,6,7,13]),(2,3,3,[3,9,16]),(2,4,3,[4,10,17]),(2,8,2,[8,14]),
   (2,11,1,[11,18]),(2,12,1,[12,19]),(3,0,3,[0,3,4]),(3,1,1,[1,9]),(3,2,1,[2,10]),
   (3,5,1,[5,16]),(3,7,1,[7,17]),(3,8,1,[8,20,21]),(3,11,1,[11,22]),(3,12,1,[12,23]),
   (5,0,1,[0,8]),(5,2,1,[2,14]),(5,3,1,[3,20,21]),(7,0,1,[0,11,12]),(7,1,1,[1,18,19]),
   (7,4,1,[4,22,23]),(11,0,1,[0,15]),(23,0,1,[0,24,25])]
def maCutoffs : List ℕ := [4,8,48,6,4,4,2,2,2,4,6,4,16,16,1,3,4,1,4,5,2,4]
theorem maPGCheck : maPG = maTab3 := by decide +kernel
def maTestPair (x : ℕ × ℕ × ℕ × List ℕ) (n : ℕ) : Prop :=
  let J := fun i : Fin x.2.2.2.length => maG x.2.2.2 i.val
  ∀ v : Fin x.2.2.2.length → ℂ, (∀ j, maCyclo 244823040 (v j)) →
    maOrth x.1 x.2.2.1 J v → maVDiv 244823040 x.1 x.2.2.1
      (∑ j, v j * (maHr n (J j):ℂ))
def claim_7 : Prop := maPG = maTab3 ∧ (∀ i : Fin 22,
  (∀ n : ℕ, n ≤ maG maCutoffs i.val → maTestPair (maG maTab3 i.val) n) →
  ∀ n : ℕ, maTestPair (maG maTab3 i.val) n)


def mxX92 (i : Fin 13) : MxM :=
  ([⟨-1,-1,2,1⟩,⟨-1,0,0,-1⟩,⟨-1,1,-2,1⟩,⟨-3,-2,-4,-3⟩,⟨-3,-5,2,3⟩,⟨-3,1,-10,3⟩,
    ⟨-7,-2,4,1⟩,⟨-7,2,-4,1⟩,⟨-11,-9,-6,-5⟩,⟨-11,-3,-18,-5⟩,⟨-13,-8,-8,-5⟩,
    ⟨-13,-4,-16,-5⟩,⟨-5,-13,2,5⟩] : List MxM)[i.val]?.getD mxId
theorem mxX92ok : ∀ i, mxTwist 24 12 (mxX92 i) := by
  unfold mxTwist mxGamma mxSL
  decide +kernel
theorem mxX92sep : ∀ i j, (24:ℤ) ∣ (mxComp (mxX92 i) (mxInv (mxX92 j))).c →
    (12:ℤ) ∣ (mxComp (mxX92 i) (mxInv (mxX92 j))).b → i = j := by
  decide +kernel
theorem refute_claim_92 : ¬ claim_92 := by
  rintro ⟨⟨e⟩,_⟩
  let F : Fin 13 → ↥(mxQuot (mxConjLower 24 12) (mxTwist 24 12)) :=
    fun i => ⟨mxCoset (mxConjLower 24 12) (mxX92 i), mxX92 i, mxX92ok i,rfl⟩
  have hi : Function.Injective F := by
    intro i j h
    have he : mxCoset (mxConjLower 24 12) (mxX92 i) = mxCoset (mxConjLower 24 12) (mxX92 j) :=
      congrArg Subtype.val h
    have hj : mxX92 i ∈ mxCoset (mxConjLower 24 12) (mxX92 j) := by
      rw [← he]
      exact ⟨mxId,by norm_num [mxConjLower,mxGamma,mxSL,mxId],by simp [mxComp,mxId]⟩
    obtain ⟨A,ha,ha'⟩ := hj
    have heq : mxComp (mxX92 i) (mxInv (mxX92 j)) = A := by
      rw [← ha']
      have hx := (mxX92ok j).1.1
      unfold mxSL at hx
      conv => rhs; rw [show A = ⟨A.a,A.b,A.c,A.d⟩ from rfl]
      unfold mxComp mxInv
      dsimp
      congr 1
      · linear_combination A.a*hx
      · linear_combination A.b*hx
      · linear_combination A.c*hx
      · linear_combination A.d*hx
    exact mxX92sep _ _ (heq.symm ▸ ha.1.2) (heq.symm ▸ ha.2)
  have hv := Fintype.card_le_of_injective _ (e.injective.comp hi)
  simp at hv


def mxIdx (j : ℕ) : ℕ := maG maGid j
def mxAB (g : ℕ) := g < 26
def mxRadD (g : ℕ) : ℕ := maG maDisc g
def mxCharPair (i g : ℕ) : ℤ × ℤ :=
  (maG (maG maAtlas i) (2*g), maG (maG maAtlas i) (2*g+1))
def mxHeadC (g k : ℕ) : ℚ :=
  (((List.range (k+1)).map fun i =>
    maEta 0 [-1,-1,-1] (k-i) * (maW (maG [0,1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,20,22,24] (mxIdx g)) * maScale * maBase i - 24 * maF (mxIdx g) i)).sum : ℤ) / (maDen:ℚ)
noncomputable def mxChr (i g : ℕ) : ℂ :=
  ((mxCharPair i g).1+ (mxCharPair i g).2*Complex.I*Real.sqrt (mxRadD g))/2
def mxCentr (j : ℕ) : ℕ :=
  ([244823040,21504,7680,1080,504,384,128,96,60,24,24,42,16,20,11,12,12,14,15,21,23] : List ℕ)[j]?.getD 0
noncomputable def mxMu (i k : ℕ) : ℂ :=
  ∑ g ∈ Finset.range 26, (mxHeadC g k:ℂ)/mxCentr (mxIdx g) * star (mxChr i g)
def claim_62 : Prop := ∀ i : ℕ, i < 26 → ∀ k : ℕ, 0 < k →
  (mxMu i k).im = 0 ∧
  (mxHeadC 0 k:ℝ)/244823040*(mxChr i 0).re -
    (∑ g ∈ Finset.Icc 1 25, |(mxHeadC g k:ℝ)|/mxCentr (mxIdx g) * ‖mxChr i g‖) ≤
      (mxMu i k).re ∧
  (∀ g, mxAB g → ‖mxChr i g‖ ≤ (mxChr i 0).re)
def mxCI (g : ℕ) : ℕ :=
  ([0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15,16,17,19,18,21,20,23,22,25,24] : List ℕ)[g]?.getD 26

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem mxRank : ∀ i g : Fin 26,
    0 ≤ (mxCharPair i 0).1 ∧ (mxCharPair i 0).2 = 0 ∧
    (mxCharPair i g).1^2 + (mxRadD g : ℤ)*(mxCharPair i g).2^2 ≤ (mxCharPair i 0).1^2 ∧
    mxCI g < 26 ∧ mxCI (mxCI g) = g.val ∧ mxIdx (mxCI g) = mxIdx g ∧
    mxRadD (mxCI g) = mxRadD g ∧ (mxCharPair i (mxCI g)).2 = -(mxCharPair i g).2 := by
  decide +kernel

theorem mxChrRe (i g : ℕ) : (mxChr i g).re = (mxCharPair i g).1/2 := by
  simp [mxChr]
theorem mxChrIm (i g : ℕ) :
    (mxChr i g).im = (mxCharPair i g).2*Real.sqrt (mxRadD g)/2 := by
  simp [mxChr]

theorem mxDeg (i g : ℕ) (hi : i<26) (hg : g<26) :
    ‖mxChr i g‖ ≤ (mxChr i 0).re := by
  have ht := mxRank ⟨i,hi⟩ ⟨g,hg⟩
  have ha : (0:ℝ) ≤ (mxCharPair i 0).1 := by exact_mod_cast ht.1
  have hb : ((mxCharPair i g).1:ℝ)^2 + (mxRadD g:ℝ)*((mxCharPair i g).2:ℝ)^2 ≤
      ((mxCharPair i 0).1:ℝ)^2 := by exact_mod_cast ht.2.2.1
  rw [mxChrRe]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply,mxChrRe,mxChrIm]
  have hs := Real.sq_sqrt (by positivity : (0:ℝ) ≤ mxRadD g)
  linarith [congrArg (fun x : ℝ => x*((mxCharPair i g).2:ℝ)^2) hs]

theorem mxREMu (i k : ℕ) :
    (mxMu i k).re = ∑ g ∈ Finset.range 26,
     (mxHeadC g k:ℝ)/mxCentr (mxIdx g) * (mxChr i g).re := by
  unfold mxMu
  rw [← Complex.reCLM_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [Complex.reCLM_apply]
  rw [Complex.mul_re]
  rw [show (mxHeadC g k:ℂ)/mxCentr (mxIdx g) =
    (((mxHeadC g k:ℝ)/mxCentr (mxIdx g):ℝ):ℂ) by push_cast;rfl]
  simp

theorem mxRealMu (i k : ℕ) (hi : i < 26) : (mxMu i k).im = 0 := by
  let T := fun g => (mxHeadC g k:ℝ)/mxCentr (mxIdx g) * -(mxChr i g).im
  have he : (mxMu i k).im = ∑ g ∈ Finset.range 26, T g := by
    unfold mxMu
    rw [← Complex.imCLM_apply]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [Complex.imCLM_apply]
    rw [Complex.mul_im]
    rw [show (mxHeadC g k:ℂ)/mxCentr (mxIdx g) =
      (((mxHeadC g k:ℝ)/mxCentr (mxIdx g):ℝ):ℂ) by push_cast;rfl]
    simp [T]
  have hh (g : ℕ) (hg : g ∈ Finset.range 26) : mxCI g ∈ Finset.range 26 ∧ mxCI (mxCI g) = g ∧
      mxIdx (mxCI g) = mxIdx g ∧ mxRadD (mxCI g) = mxRadD g ∧
      (mxCharPair i (mxCI g)).2 = -(mxCharPair i g).2 := by
    rw [Finset.mem_range]
    exact (mxRank ⟨i,hi⟩ ⟨g,Finset.mem_range.mp hg⟩).2.2.2
  have ha : (∑ g ∈ Finset.range 26, T g) = ∑ g ∈ Finset.range 26, -T g := by
    refine Finset.sum_bij' (fun g _ => mxCI g) (fun g _ => mxCI g)
      (fun g hg => (hh g hg).1) (fun g hg => (hh g hg).1)
      (fun g hg => (hh g hg).2.1) (fun g hg => (hh g hg).2.1) ?_
    intro g hg
    obtain ⟨_,_,hv,hd,hc⟩ := hh g hg
    simp [T,mxHeadC,mxChrIm,hv,hd,hc]
    ring
  rw [Finset.sum_neg_distrib] at ha
  linarith

theorem prove_claim_62 : claim_62 := by
  intro i hi k _
  refine ⟨mxRealMu i k hi,?_,fun g hg => mxDeg i g hi hg⟩
  have he : Finset.range 26 = insert 0 (Finset.Icc 1 25) := by
    ext g
    simp
    omega
  rw [mxREMu,he,Finset.sum_insert (by simp)]
  have hc : mxCentr (mxIdx 0) = 244823040 := rfl
  rw [hc]
  push_cast
  rw [sub_eq_add_neg, add_le_add_iff_left, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro g hg
  have hv := neg_le_abs ((mxHeadC g k:ℝ)/mxCentr (mxIdx g) * (mxChr i g).re)
  rw [abs_mul,abs_div, abs_of_nonneg (Nat.cast_nonneg (mxCentr (mxIdx g)) : (0:ℝ) ≤ _)] at hv
  linarith [mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (mxChr i g))
    (show 0 ≤ |(mxHeadC g k:ℝ)|/mxCentr (mxIdx g) by positivity)]

def claim_87 : Prop := ∀ k : ℕ, 5 ≤ k → Real.log k < 12*(k:ℝ)^(1/12:ℝ)-12
theorem prove_claim_87 : claim_87 := by
  intro k hk
  have hv : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hp : (0:ℝ) < k := by linarith
  have h1 : 1 < (k:ℝ)^(1/12:ℝ) := Real.one_lt_rpow hv (by norm_num)
  have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < (k:ℝ)^(1/12:ℝ)) (ne_of_gt h1)
  rw [Real.log_rpow hp] at h
  linarith

def maEHnumerator (d n : ℕ) : ℤ :=
  if n = 0 then (d:ℤ)-1 else
    24 * (maSig n - if n % d = 0 then (d:ℤ)*maSig (n/d) else 0)

theorem maEHnormalize (d n : ℕ) (hd : 1 < d) : maEHnumerator d n = maEnum 1 d n := by
  by_cases hn : n = 0
  · subst n
    simp [maEHnumerator,maEnum,maDil,maE2]
  by_cases h : n % d = 0
  · have hq : n / d ≠ 0 := by
      have he := Nat.div_add_mod n d
      intro e
      simp [e,h] at he
      omega
    simp [maEHnumerator,maEnum,maDil,maE2,h,hn,hq]
    <;> ring
  · simp [maEHnumerator,maEnum,maDil,maE2,h,hn]
    <;> ring

def maEHscaled (d : ℕ) (z : ℤ) (n : ℕ) := z * maEHnumerator d n

def claim_28 : Prop :=
  (∀ n : ℕ, maF 1 n = maEHscaled 2 (5765760) n) ∧
  (List.range 10).map (maF 1) = maFP1
theorem prove_claim_28 : claim_28 := by
  refine ⟨?_,maNormF1⟩
  intro n
  simp only [maEHscaled,maEHnormalize _ _ (by decide : 1 < 2)]
  rfl

def claim_30 : Prop :=
  (∀ n : ℕ, maF 3 n = maEHscaled 3 (3243240) n) ∧
  (List.range 10).map (maF 3) = maFP3
theorem prove_claim_30 : claim_30 := by
  refine ⟨?_,maNormF3⟩
  intro n
  simp only [maEHscaled,maEHnormalize _ _ (by decide : 1 < 3)]
  rfl

def claim_33 : Prop :=
  (∀ n : ℕ, maF 6 n = maEHscaled 4 (2882880) n + maEHscaled 2 (-1441440) n) ∧
  (List.range 10).map (maF 6) = maFP6
theorem prove_claim_33 : claim_33 := by
  refine ⟨?_,maNormF6⟩
  intro n
  simp only [maEHscaled,maEHnormalize _ _ (by decide : 1 < 4),maEHnormalize _ _ (by decide : 1 < 2)]
  rfl

def claim_35 : Prop :=
  (∀ n : ℕ, maF 8 n = maEHscaled 5 (1801800) n) ∧
  (List.range 10).map (maF 8) = maFP8
theorem prove_claim_35 : claim_35 := by
  refine ⟨?_,maNormF8⟩
  intro n
  simp only [maEHscaled,maEHnormalize _ _ (by decide : 1 < 5)]
  rfl

def claim_36 : Prop :=
  (∀ n : ℕ, maF 9 n = maEHscaled 6 (2162160) n + maEHscaled 3 (-1081080) n + maEHscaled 2 (-720720) n) ∧
  (List.range 10).map (maF 9) = maFP9
theorem prove_claim_36 : claim_36 := by
  refine ⟨?_,maNormF9⟩
  intro n
  simp only [maEHscaled,maEHnormalize _ _ (by decide : 1 < 6),maEHnormalize _ _ (by decide : 1 < 3),maEHnormalize _ _ (by decide : 1 < 2)]
  rfl

def claim_38 : Prop :=
  (∀ n : ℕ, maF 11 n = maEHscaled 7 (1261260) n) ∧
  (List.range 10).map (maF 11) = maFP11
theorem prove_claim_38 : claim_38 := by
  refine ⟨?_,maNormF11⟩
  intro n
  simp only [maEHscaled,maEHnormalize _ _ (by decide : 1 < 7)]
  rfl

def claim_39 : Prop :=
  (∀ n : ℕ, maF 12 n = maEHscaled 8 (1441440) n + maEHscaled 4 (-720720) n) ∧
  (List.range 10).map (maF 12) = maFP12
theorem prove_claim_39 : claim_39 := by
  refine ⟨?_,maNormF12⟩
  intro n
  simp only [maEHscaled,maEHnormalize _ _ (by decide : 1 < 8),maEHnormalize _ _ (by decide : 1 < 4)]
  rfl

def claim_41 : Prop :=
  (∀ n : ℕ, maF 14 n = maEHscaled 11 (792792) n + (-19027008) * maEta 1 [1, 1, 11, 11] n) ∧
  (List.range 10).map (maF 14) = maFP14
theorem prove_claim_41 : claim_41 := by
  refine ⟨?_,maNormF14⟩
  intro n
  simp only [maEHscaled,maEHnormalize _ _ (by decide : 1 < 11)]
  rfl

def claim_44 : Prop :=
  (∀ n : ℕ, maF 17 n = maEHscaled 14 (840840) n + maEHscaled 7 (-420420) n + maEHscaled 2 (-120120) n + (-20180160) * maEta 1 [1, 2, 7, 14] n) ∧
  (List.range 10).map (maF 17) = maFP17
theorem prove_claim_44 : claim_44 := by
  refine ⟨?_,maNormF17⟩
  intro n
  simp only [maEHscaled,maEHnormalize _ _ (by decide : 1 < 14),maEHnormalize _ _ (by decide : 1 < 7),maEHnormalize _ _ (by decide : 1 < 2)]
  rfl

def claim_45 : Prop :=
  (∀ n : ℕ, maF 18 n = maEHscaled 15 (675675) n + maEHscaled 5 (-225225) n + maEHscaled 3 (-135135) n + (-16216200) * maEta 1 [1, 3, 5, 15] n) ∧
  (List.range 10).map (maF 18) = maFP18
theorem prove_claim_45 : claim_45 := by
  refine ⟨?_,maNormF18⟩
  intro n
  simp only [maEHscaled,maEHnormalize _ _ (by decide : 1 < 15),maEHnormalize _ _ (by decide : 1 < 5),maEHnormalize _ _ (by decide : 1 < 3)]
  rfl

def claim_47 : Prop :=
  (∀ n : ℕ, maF 20 n = maEHscaled 23 (376740) n + (-298378080) * maEta 2 [1, 1, 23, 23] n + (397837440) * maEta 4 [2, 2, 46, 46] n + (397837440) * maEta 3 [1, 2, 23, 46] n + (99459360) * maEta 1 [1, 1, 1, 23, 23, 23, -2, -46] n) ∧
  (List.range 10).map (maF 20) = maFP20

theorem refute_claim_47 : ¬ claim_47 := by
  intro h
  have e := h.1 1
  revert e
  decide +kernel

def claim_48 : Prop := ∀ i : ℕ, (24 : ℤ) ∣ (maEHnumerator 2 i - if i = 0 then 1 else 0)
theorem prove_claim_48 : claim_48 := by
  intro i
  by_cases h : i = 0
  · subst i
    norm_num [maEHnumerator]
  · simp only [maEHnumerator, if_neg h, sub_zero]
    exact dvd_mul_right 24 _

def claim_49 : Prop := ∀ i : ℕ, (12 : ℤ)*2 ∣ (maEHnumerator 3 i - if i = 0 then 2 else 0)
theorem prove_claim_49 : claim_49 := by
  intro i
  by_cases h : i = 0
  · subst i
    norm_num [maEHnumerator]
  · simp only [maEHnumerator, if_neg h, sub_zero]
    exact dvd_mul_right 24 _

def claim_67 : Prop := ∀ n h : ℕ, 0 < n → 0 < h → h ∣ Nat.gcd n 24 → ∀ k : ℤ, 0 < k →
  ∀ c : ℕ, 0 < c → ‖mxS k n h c‖ ≤ 1

def claim_68 : Prop := ∀ n h : ℕ, 0 < n → 0 < h → h ∣ Nat.gcd n 24 → ∀ k : ℤ, 0 < k →
  ∃ C : ℝ, 0 < C ∧ ∃ c₀ : ℕ, 0 < c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ‖mxS k n h c‖ ≤ C * Real.sqrt c

def claim_69 : Prop := ∀ n h : ℕ, 0 < n → 0 < h → h ∣ Nat.gcd n 24 → ∀ k : ℤ, 0 < k →
  (∀ c : ℕ, 0 < c → ‖mxS k n h c‖ ≤ 1) →
  let K := mxKR k
  let L := ⌊mxCut n k⌋₊
  let B := Real.sqrt n/(Real.pi*K) * ∑ c ∈ Finset.Icc 2 L,
    1 / Real.sqrt c * Real.exp (Real.pi*K/(2*n*c))
  ‖(↑(1/Real.sqrt K):ℂ) * ∑ c ∈ Finset.Icc 2 L,
    (↑(1/(c:ℝ) * mxBes (Real.pi*K/(2*n*c))) : ℂ) * mxS k n h c‖ ≤ B ∧
    B < 1/Real.sqrt (2*n) * Real.exp (Real.pi*K/(4*n))

def claim_70 : Prop := ∀ n h : ℕ, 0 < n → 0 < h → h ∣ Nat.gcd n 24 → ∀ k : ℤ, 0 < k →
  (∀ c : ℕ, 0 < c → ‖mxS k n h c‖ ≤ 1) →
  let L := ⌈mxCut n k⌉₊
  ∃ t u z : ℂ, ∃ a : ℝ, mxLim L (mxTail k n h) t ∧ mxLim L (mxZTerm k n h) u ∧
    mxLim 1 (mxZTerm k n h) z ∧
    Filter.Tendsto (fun N => ∑ c ∈ Finset.Icc L N, (c:ℝ)^(-7/2:ℝ)) Filter.atTop (nhds a) ∧
    ‖(↑(1/Real.sqrt (mxKR k)):ℂ) * t‖ ≤ ‖u‖ + Real.pi^2*(8*(k:ℝ)-1)/(20*(n:ℝ)^(7/2:ℝ))*a ∧
    ‖u‖ + Real.pi^2*(8*(k:ℝ)-1)/(20*(n:ℝ)^(7/2:ℝ))*a ≤
      ‖z‖ + Real.pi*mxKR k/(n:ℝ)^(5/2:ℝ) + 7*Real.pi^2*(8*(k:ℝ)-1)/(80*(n:ℝ)^(7/2:ℝ))

def claim_71 : Prop := ∀ n h : ℕ, 0 < n → 0 < h → h ∣ Nat.gcd n 24 → ∀ k : ℤ, 0 < k →
  (∃ z, mxLim 1 (mxZTerm k n h) z) ∧
  ¬ ∃ a : ℝ, Filter.Tendsto (fun N => ∑ c ∈ Finset.Icc 1 N, ‖mxZTerm k n h c‖)
    Filter.atTop (nhds a)

theorem refute_claim_67 : ¬ claim_67 := by
  intro h
  have hv := h 1 1 (by decide) (by decide) (by decide) 3 (by decide) 3 (by decide)
  rw [mxThree, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hv
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]

def maRRcoefficient (h e : ℕ) (F Ft G Gt H : ℕ → ℕ → ℕ) (i j : ℕ) :=
  maRR h e (maDelta i * maDelta j) (F i j) (Ft i j) (G i j) (Gt i j) (H i j) (-2) 1 0

def maRRlong (F G : ℕ → ℕ → ℕ) (i j : ℕ) : ℤ := (G i j : ℤ) - 2*F i j

def maIntegerRR : Prop :=
  (∀ h e : ℕ, ∀ F Ft G Gt H : ℕ → ℕ → ℕ, ∀ i j : ℕ,
    maRRcoefficient h e F Ft G Gt H i j =
      (((e:ℤ)-2)*(maDelta i * maDelta j), ((h:ℤ)-2*e)*(maDelta i * maDelta j), maRRlong F G i j)) ∧
  (∀ F G : ℕ → ℕ → ℕ, F = 0 → maRRlong F G = (fun i j => (G i j:ℤ)) ∧
     ∀ i j : ℕ, 0 ≤ maRRlong F G i j) ∧
  (∀ F G : Fin 26 → ℕ → ℕ → ℕ, F = 0 → ∀ a : Fin 26,
    maRRlong (F a) (G a) = (fun i j => (G a i j:ℤ)) ∧ ∀ i j, 0 ≤ maRRlong (F a) (G a) i j)

theorem maIntegerRREvidence : maIntegerRR := by
  have hlong : ∀ G : ℕ → ℕ → ℕ, maRRlong 0 G = (fun i j => (G i j:ℤ)) ∧
      ∀ i j, 0 ≤ maRRlong 0 G i j := by
    intro G
    constructor
    · funext i j
      simp [maRRlong]
    · intro i j
      simp [maRRlong]
  refine ⟨?_,?_,?_⟩
  · intro h e F Ft G Gt H i j
    simp only [maRRcoefficient,maRRlong,maRR,Prod.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  · rintro _ G rfl
    exact hlong G
  · rintro _ G rfl a
    exact hlong (G a)

theorem exactHalfLevel (n h : ℕ) (hn : 0 < n) (_hh : 0 < h)
    (hd : h ∣ Nat.gcd n 24) (hc : IsCoprime ((↑(n/h):ℤ) - 1) (2*(h:ℤ))) :
    ∃ u : ℕ, n = 2*u ∧ 0 < u ∧ h ∣ u := by
  have ha : h ∣ n := dvd_trans hd (Nat.gcd_dvd_left n 24)
  have hn' : h * (n / h) = n := Nat.mul_div_cancel' ha
  have hev : (n/h)%2 = 0 := by
    by_contra hne
    obtain ⟨a,b,hab⟩ := hc
    have hodd : ((n/h:ℕ):ℤ)-1 = 2*((↑((n/h)/2):ℤ)) := by omega
    have : 2*(a*((↑((n/h)/2):ℤ)) + b*h) = 1 := by
      rw [hodd] at hab
      linear_combination hab
    omega
  have he : n/h = 2*((n/h)/2) := by omega
  rw [he] at hn'
  have hmul : n = 2*(h*((n/h)/2)) := by
    calc
      n = h*(2*((n/h)/2)) := hn'.symm
      _ = _ := by ring
  exact ⟨h*((n/h)/2),hmul,by omega,dvd_mul_right _ _⟩


theorem maEisensteinDisagreementAtTwo :
    maEnum 0 2 0 = 0 ∧ maEnum 2 2 0 = 1 ∧ maEHnumerator 2 0 = 1 ∧
    maEnum 0 2 2 = 48 ∧ maEnum 2 2 2 = 48 ∧ maEHnumerator 2 2 = 24 := by decide +kernel

theorem maTable4Last :
    maT4N[15]? = some 16 ∧ maT4Index[15]? = some 48 ∧ maInd 16 = 24 := by decide +kernel

theorem maTable5BothImages :
    maG maT5 18 = 58 ∧ maG maT5 19 = 59 ∧
    maG maLocalToCo (maG maMtoLocal 18) = 59 ∧
    maG maLocalToCo (maG maMtoLocal 19) = 59 := by decide +kernel

theorem maRawMod3Test :
    maTF 0 = 2 ∧ maT34 0 = 1 ∧ maDelta 0 = 1 ∧ ¬ (3:ℤ) ∣ maTF 0 - 1 := by decide +kernel

theorem maPair35AtTwo :
    maHead 2 8 = 2*maDen ∧ maHead 2 20 = -maDen ∧
    maCong 3 (maHead 2 8 - maHead 2 20) ∧ ¬ maCong 5 (maHead 2 8 - maHead 2 20) := by
  unfold maCong
  decide +kernel

theorem maLiftDimensionParts :
    (maGivenLift.map (fun u => u.1.toNat * maG maSmallDimensions u.2)).sum = 56534604 ∧
    (maGivenLift.map (fun u => (-u.1).toNat * maG maSmallDimensions u.2)).sum = 56534514 := by
  decide +kernel

def maLeftE22 (n : ℕ) := maEs 0 2 maScale n

def maLeftE23 (n : ℕ) := maEs 0 3 (maScale / 2) n

def maLeft2F (n : ℕ) :=
  let f := fun j => maF j n
  maFCg 4 (2*f 7-2*f 12-maLeftE22 n) ∧ maFCg 4 (f 6-2*f 12+f 7) ∧
  maFCg 8 (f 5-f 6-2*f 7+2*f 12) ∧
  maFCg 16 (f 2-3*f 5-4*f 6-2*f 7-8*f 12-8*maLeftE22 n) ∧
  maFCg 64 (f 1+f 2-4*f 5-6*f 6+8*f 12) ∧
  maFCg 1024 (7*f 1-6*f 2+8*f 5+24*f 6+32*f 7-64*f 12)

def maLeftPair58 : Prop :=
  let A := ∀ n, ∀ j ∈ ([11,12] : List ℕ), ∀ l ∈ ([22,23] : List ℕ),
     maCong 3 (maHead n j - maHead n l)
  let B := ∀ n, maFCg 3 (4*maF 11 n - maF 19 n - 2*maLeftE23 n)
  A ∧ (A ↔ B) ∧ maInd 63 / 6 = 16

theorem maDisproveAtZero58 : ¬ maLeftPair58 := by
  intro h
  have e := (h.2.1.mp h.1) 0
  unfold maFCg at e
  revert e
  decide +kernel

def maLeftPair59 : Prop :=
  let A := ∀ n, maCong 2 (maHead n 3 - maHead n 9) ∧
    maCong 8 (maHead n 3 + maHead n 9 - 2*maHead n 16)
  let B := ∀ n, maFCg 2 (maF 3 n - maF 9 n) ∧
    maFCg 8 (maF 3 n + 9*maF 9 n - 2*maF 15 n + 2*maLeftE22 n)
  maSpan 2 3 ![3,9,16] ![![2,-2,0],![1,1,1]] ∧ A ∧ (A ↔ B) ∧ maInd 6/6 = 2 ∧ maInd 24/6 = 8

def maLeftPair60 : Prop :=
  let A := ∀ n, maCong 3 (maHead n 0 - maHead n 4) ∧
    maCong 27 (maHead n 3 - 3*maHead n 4 + 2*maHead n 0)
  let B := ∀ n, maFCg 3 (maF 4 n - 2*maLeftE23 n) ∧
    maFCg 27 (4*maF 3 n - 12*maF 4 n - 9*maLeftE23 n)
  maSpan 3 3 ![0,3,4] ![![1,1,1],![0,9,3],![0,0,9]] ∧ A ∧ (A ↔ B)

def maLeftPair61 : Prop :=
  maSpan 2 10 ![0,1,2,5,6,7,13] ![![1,1,1,1,1,1,1],![-22,-6,2,2,-2,2,0],
    ![44,12,28,4,4,0,0],![-24,8,24,8,0,0,0],![-208,-16,16,0,0,0,0],![448,64,0,0,0,0,0]] ∧
  (∀ n, ma2H n) ∧ ((∀ n, ma2H n) ↔ (∀ n, maLeft2F n)) ∧
  maMod (mxGamma 16) 2 (fun _ => 1) 1 (fun n => (maLeftE22 n : ℂ) / maScale) ∧
  ∀ j ∈ ([0,1,2,5,6,7,13] : List ℕ), maMod (mxGamma 16) 2 (fun _ => 1) 1 (maFQ j)

abbrev rSeries := ℚ → ℚ → ℕ

def rZRR (eps h : ℕ) (F F' G G' H : rSeries) (p q : ℚ) (u v w U V W : ℤ) : ℤ :=
  let d := if p = 0 ∧ q = 0 then (1:ℤ) else 0
  d * (u*U + h*v*V + eps*(u*V + v*U)) + F p q*w*U + F' p q*u*W +
    G p q*w*V + G' p q*v*W + H p q*w*W

def rNonBPS (F G : rSeries) (p q : ℚ) : ℤ := (G p q:ℤ) - 2 * F p q

def rPhi (eps h : ℕ) (F G : rSeries) (p q : ℚ) (u v w : ℤ) : ℤ :=
  let d := if p = 0 ∧ q = 0 then (1:ℤ) else 0
  d * (((eps:ℤ)-2)*u + ((h:ℤ)-2*eps)*v) + rNonBPS F G p q*w

def claim_126 : Prop :=
  (∀ (eps h : ℕ) (F F' G G' H : rSeries) (p q : ℚ) (u v w : ℤ),
    rZRR eps h F F' G G' H p q u v w (-2) 1 0 = rPhi eps h F G p q u v w) ∧
  (∀ F F' G G' H p q u v w, rZRR 0 20 F F' G G' H p q u v w (-2) 1 0 =
    (if p = 0 ∧ q = 0 then (-2:ℤ)*u + 20*v else 0) + rNonBPS F G p q*w) ∧
  (∀ F G : rSeries, (∀ p q, F p q = 0) →
    ∀ p q, rNonBPS F G p q = (G p q:ℤ) ∧ 0 ≤ rNonBPS F G p q) ∧
  (∀ (J : Type) [Fintype J] (F G : J → rSeries), (∀ j p q, F j p q = 0) →
    ∀ j p q, rNonBPS (F j) (G j) p q = (G j p q:ℤ) ∧ 0 ≤ rNonBPS (F j) (G j) p q)

theorem prove_claim_126 : claim_126 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro eps h F F' G G' H p q u v w
    unfold rZRR rPhi rNonBPS
    ring
  · intro F F' G G' H p q u v w
    unfold rZRR rNonBPS
    split <;> push_cast <;> ring
  · intro F G h p q;simp [rNonBPS,h]
  · intro J _ F G h j p q;simp [rNonBPS,h]

def mxWithoutUniform69 : Prop := ∀ n h : ℕ, 0 < n → 0 < h → h ∣ Nat.gcd n 24 → ∀ k : ℤ, 0 < k →
  let K := mxKR k
  let L := ⌊mxCut n k⌋₊
  let B := Real.sqrt n/(Real.pi*K) * ∑ c ∈ Finset.Icc 2 L,
    1 / Real.sqrt c * Real.exp (Real.pi*K/(2*n*c))
  ‖(↑(1/Real.sqrt K):ℂ) * ∑ c ∈ Finset.Icc 2 L,
    (↑(1/(c:ℝ) * mxBes (Real.pi*K/(2*n*c))) : ℂ) * mxS k n h c‖ ≤ B ∧
    B < 1/Real.sqrt (2*n) * Real.exp (Real.pi*K/(4*n))

def mxWithoutUniform70 : Prop := ∀ n h : ℕ, 0 < n → 0 < h → h ∣ Nat.gcd n 24 → ∀ k : ℤ, 0 < k →
  let L := ⌈mxCut n k⌉₊
  ∃ t u z : ℂ, ∃ a : ℝ, mxLim L (mxTail k n h) t ∧ mxLim L (mxZTerm k n h) u ∧
    mxLim 1 (mxZTerm k n h) z ∧
    Filter.Tendsto (fun N => ∑ c ∈ Finset.Icc L N, (c:ℝ)^(-7/2:ℝ)) Filter.atTop (nhds a) ∧
    ‖(↑(1/Real.sqrt (mxKR k)):ℂ) * t‖ ≤ ‖u‖ + Real.pi^2*(8*(k:ℝ)-1)/(20*(n:ℝ)^(7/2:ℝ))*a ∧
    ‖u‖ + Real.pi^2*(8*(k:ℝ)-1)/(20*(n:ℝ)^(7/2:ℝ))*a ≤
      ‖z‖ + Real.pi*mxKR k/(n:ℝ)^(5/2:ℝ) + 7*Real.pi^2*(8*(k:ℝ)-1)/(80*(n:ℝ)^(7/2:ℝ))

end Audit.A2892
