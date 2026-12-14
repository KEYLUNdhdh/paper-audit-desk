import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Data.NNRat.Floor
import Mathlib.InformationTheory.Hamming
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633

/-!
  Formalisation of Dwork & Rothblum, Concentrated Differential Privacy (arXiv:1603.01887v2).

  Two frameworks are used, matching the paper's own settings:

  * Measure-theoretic (`SubG`, `DsubGm`): `SubG X mu tau` is Definition 2.5 via Mathlib's
    `ProbabilityTheory.HasSubgaussianMGF X (‖τ‖₊ ^ 2) μ`, and `DsubGm` uses Mathlib's
    Radon-Nikodym log-likelihood ratio `MeasureTheory.llr` (for the Gaussian mechanism
    in Theorem 3.5 and Corollary 3.6, and general RVs in Section 2 and Corollary 3.4).

  * Discrete finite (`IsProb`, `KLd`, `MaxDivd`, `SymMaxDiv`, `IsAntipodal`, `DsubGd`,
    `adaptiveJoint`): matching Definitions 2.1, 2.2, 3.1, 3.2, 3.12 and Sections 3-4.
-/

/-! ### Shared Definitions -/

/-- Definition 2.5: `X` is `τ`-subgaussian on the probability space `μ`. -/
def SubG {Ω : Type} [mΩ : MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω) (τ : ℝ) : Prop :=
  ProbabilityTheory.HasSubgaussianMGF X (‖τ‖₊ ^ 2) μ

/-- A probability weight function on a finite type (discrete setting). -/
def IsProb {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Strictly positive probability weights on the entire domain (common support). -/
def PosSupport {α : Type} (p : α → ℝ) : Prop :=
  ∀ a, 0 < p a

/-- Definition 2.1, discrete form: `∑ a, p a * Real.log (p a / q a)`. -/
noncomputable def KLd {α : Type} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, p a * Real.log (p a / q a)

/-- Pointwise max-divergence bound `p a ≤ exp ε * q a`. -/
def MaxDivd {α : Type} (p q : α → ℝ) (ε : ℝ) : Prop :=
  ∀ a, p a ≤ Real.exp ε * q a

/-- Definition 2.2, symmetric max-divergence on a nonempty finite common support. -/
noncomputable def SymMaxDiv {α : Type} [Fintype α] [Nonempty α] (p q : α → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a => |Real.log (p a / q a)|)

/-- Pointwise antipodal condition with parameter `ε`. -/
def MDd {α : Type} (p q : α → ℝ) (ε : ℝ) : Prop :=
  ∀ a, Real.log (p a / q a) = -ε ∨ Real.log (p a / q a) = 0 ∨ Real.log (p a / q a) = ε

/-- Definition 3.12: antipodal distributions with common support `α`. -/
def IsAntipodal {α : Type} [Fintype α] [Nonempty α] (p q : α → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ SymMaxDiv p q ≤ ε ∧ MDd p q ε

/-- Definition 3.2, discrete form: `D_subG(p || q) ⪯ (μ, τ)`. -/
def DsubGd {α : Type} [Fintype α] (p q : α → ℝ) (μ τ : ℝ) : Prop :=
  KLd p q ≤ μ ∧
  ∀ (lam : ℝ), ∑ a, p a * Real.exp (lam * (Real.log (p a / q a) - KLd p q)) ≤
    Real.exp (lam ^ 2 * τ ^ 2 / 2)

/-- Definition 3.2, measure-theoretic form using `MeasureTheory.llr`. -/
def DsubGm {Ω : Type} [MeasurableSpace Ω] (Y Z : MeasureTheory.Measure Ω) (μ τ : ℝ) : Prop :=
  MeasureTheory.Integrable (MeasureTheory.llr Y Z) Y ∧
  (∫ ω, MeasureTheory.llr Y Z ω ∂Y) ≤ μ ∧
  SubG (fun ω => MeasureTheory.llr Y Z ω - ∫ ω', MeasureTheory.llr Y Z ω' ∂Y) Y τ

/-- Definition 2.4, discrete (ε, δ)-DP for databases `Fin n → U` (adjacent = Hamming distance 1). -/
def IsApproxDP {U α : Type} [DecidableEq U] [Fintype α] {n : ℕ}
    (M : (Fin n → U) → α → ℝ) (ε δ : ℝ) : Prop :=
  (∀ d, IsProb (M d)) ∧
  ∀ d d', hammingDist d d' = 1 → ∀ S : Finset α,
    (∑ a ∈ S, M d a) ≤ Real.exp ε * (∑ a ∈ S, M d' a) + δ

/-- Definition 2.3, discrete (ε, 0)-DP on a common positive support. -/
def IsPureDP {U α : Type} [DecidableEq U] [Fintype α] {n : ℕ}
    (M : (Fin n → U) → α → ℝ) (ε : ℝ) : Prop :=
  (∀ d, IsProb (M d) ∧ PosSupport (M d)) ∧
  ∀ d d', hammingDist d d' = 1 → MaxDivd (M d) (M d') ε

/-- Definition 3.3, discrete (μ, τ)-CDP on a common positive support. -/
def IsCDPd {U α : Type} [DecidableEq U] [Fintype α] {n : ℕ}
    (M : (Fin n → U) → α → ℝ) (μ τ : ℝ) : Prop :=
  (∀ d, IsProb (M d) ∧ PosSupport (M d)) ∧
  ∀ d d', hammingDist d d' = 1 → DsubGd (M d) (M d') μ τ

/-- Prefix projection of a `k`-step trace up to step `i`. -/
def prefixOf {k : ℕ} {α : Fin k → Type} (i : Fin k) (y : (j : Fin k) → α j) :
    (j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩ :=
  fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩

/-- Joint distribution of a `k`-step adaptive composition game. -/
noncomputable def adaptiveJoint {k : ℕ} {α : Fin k → Type}
    (step : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → α i → ℝ)
    (y : (i : Fin k) → α i) : ℝ :=
  ∏ i : Fin k, step i (prefixOf i y) (y i)

/-- Antipodal split construction from the proof of Lemma 3.13 / Proposition 3.15. -/
noncomputable def splitSign {α : Type} (D D' : α → ℝ) (x : α) : ℝ :=
  if D' x ≤ D x then 1 else -1

noncomputable def splitM' {α : Type} (D D' : α → ℝ) (ε : ℝ) (x : α) : ℝ :=
  (D x - D' x) / (Real.exp (splitSign D D' x * ε) - 1)

noncomputable def splitM {α : Type} (D D' : α → ℝ) (ε : ℝ) (x : α) : ℝ :=
  Real.exp (splitSign D D' x * ε) * splitM' D D' ε x

/-! ### Core Subgaussian Helpers (Section 2) -/

theorem subG_nnreal_coe (τ : ℝ) : ((‖τ‖₊ ^ 2 : NNReal) : ℝ) = τ ^ 2 := by
  push_cast
  rw [Real.norm_eq_abs, sq_abs]

theorem tail_up {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {X : Ω → ℝ} {τ t : ℝ} (hτ : 0 < τ) (hX : SubG X μ τ) (ht : 0 ≤ t) :
    μ.real {ω | t * τ ≤ X ω} ≤ Real.exp (-(t ^ 2) / 2) := by
  have h := ProbabilityTheory.HasSubgaussianMGF.measure_ge_le hX (ε := t * τ) (by positivity)
  have harg : -(t * τ) ^ 2 / (2 * ↑(‖τ‖₊ ^ 2)) = -(t ^ 2) / 2 := by
    rw [subG_nnreal_coe]
    have hτ' : τ ≠ 0 := ne_of_gt hτ
    field_simp
  refine h.trans (le_of_eq ?_)
  rw [harg]

/-! ### Lemma 2.6 (Subgaussian Concentration) -/

def claim_2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (X : Ω → ℝ) (τ t : ℝ),
    0 < τ → SubG X μ τ → 0 ≤ t →
      μ.real {ω | t * τ ≤ X ω} ≤ Real.exp (-(t ^ 2) / 2) ∧
        μ.real {ω | X ω ≤ -(t * τ)} ≤ Real.exp (-(t ^ 2) / 2)

theorem prove_claim_2 : claim_2 := by
  intro Ω _ μ _ X τ t hτ hX ht
  refine ⟨tail_up hτ hX ht, ?_⟩
  have h2 := tail_up hτ (ProbabilityTheory.HasSubgaussianMGF.neg hX) (t := t) ht
  have hset : {ω : Ω | X ω ≤ -(t * τ)} = {ω : Ω | t * τ ≤ -X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact h2

/-! ### Fact 2.7 (Subgaussian Variance) -/

theorem subG_integral_eq_zero {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {Y : Ω → ℝ} {τ : ℝ} (hY : SubG Y μ τ) :
    ∫ ω, Y ω ∂μ = 0 := by
  have h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y μ) := by
    rw [hY.integrableExpSet_eq_univ, interior_univ]
    trivial
  have hderiv : HasDerivAt (ProbabilityTheory.mgf Y μ) (∫ ω, Y ω ∂μ) 0 := by
    have hd := ProbabilityTheory.hasDerivAt_iteratedDeriv_mgf h0 0
    simpa [iteratedDeriv_zero] using hd
  have hmgf0 : ProbabilityTheory.mgf Y μ 0 = 1 := by
    simp [ProbabilityTheory.mgf]
  have hbound : ∀ t : ℝ, ProbabilityTheory.mgf Y μ t ≤ Real.exp (τ ^ 2 * t ^ 2 / 2) := by
    intro t
    have := hY.mgf_le t
    rwa [subG_nnreal_coe] at this
  have hderiv_rhs : HasDerivAt (fun t : ℝ => Real.exp (τ ^ 2 * t ^ 2 / 2)) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => τ ^ 2 * t ^ 2 / 2) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul (τ ^ 2 / 2) using 1
      · ext t; ring
      · ring
    simpa using h1.exp
  have hdiff : HasDerivAt (fun t : ℝ => Real.exp (τ ^ 2 * t ^ 2 / 2) - ProbabilityTheory.mgf Y μ t)
      (0 - ∫ ω, Y ω ∂μ) 0 := hderiv_rhs.sub hderiv
  have hmin : IsMinFilter (fun t : ℝ => Real.exp (τ ^ 2 * t ^ 2 / 2) - ProbabilityTheory.mgf Y μ t)
      (nhds 0) 0 := by
    refine Filter.Eventually.of_forall (fun t => ?_)
    have h1 := hbound t
    simp only [hmgf0, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, sub_self]
    linarith
  have hzero := IsLocalMin.hasDerivAt_eq_zero hmin hdiff
  linarith

theorem subG_integral_sq_le {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {Y : Ω → ℝ} {τ : ℝ} (hY : SubG Y μ τ) :
    ∫ ω, Y ω ^ 2 ∂μ ≤ τ ^ 2 := by
  have h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y μ) := by
    rw [hY.integrableExpSet_eq_univ, interior_univ]
    trivial
  have hmean : ∫ ω, Y ω ∂μ = 0 := subG_integral_eq_zero hY
  have han : AnalyticAt ℝ (ProbabilityTheory.mgf Y μ) 0 := by
    simpa [iteratedDeriv_zero] using ProbabilityTheory.analyticAt_iteratedDeriv_mgf h0 0
  obtain ⟨G, hG, hdecomp⟩ := han.exists_eq_sum_add_pow_mul 3
  have hmgf0 : iteratedDeriv 0 (ProbabilityTheory.mgf Y μ) 0 = 1 := by
    simp [iteratedDeriv_zero, ProbabilityTheory.mgf]
  have hmgf1 : iteratedDeriv 1 (ProbabilityTheory.mgf Y μ) 0 = 0 := by
    rw [ProbabilityTheory.iteratedDeriv_mgf_zero h0 1]
    simpa using hmean
  have hmgf2 : iteratedDeriv 2 (ProbabilityTheory.mgf Y μ) 0 = ∫ ω, Y ω ^ 2 ∂μ := by
    rw [ProbabilityTheory.iteratedDeriv_mgf_zero h0 2]
    rfl
  have hexp_an : AnalyticAt ℝ (fun t : ℝ => Real.exp (τ ^ 2 * t ^ 2 / 2)) 0 := by
    fun_prop
  have hlim_rhs : Filter.Tendsto
      (fun t : ℝ => (Real.exp (τ ^ 2 * t ^ 2 / 2) - 1) / (t ^ 2 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (τ ^ 2)) := by
    have hd_exp : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
    have hslope := hd_exp.tendsto_slope_zero
    have hquad : Filter.Tendsto (fun t : ℝ => τ ^ 2 * t ^ 2 / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun t : ℝ => τ ^ 2 * t ^ 2 / 2) := by fun_prop
      have hct : Filter.Tendsto (fun t : ℝ => τ ^ 2 * t ^ 2 / 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (τ ^ 2 * (0 : ℝ) ^ 2 / 2)) :=
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using hct
    by_cases hτ0 : τ = 0
    · subst hτ0
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_div, Real.exp_zero, sub_self,
        zero_div]
      exact tendsto_const_nhds
    · have hτpos : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ0
      have hquad_ne : Filter.Tendsto (fun t : ℝ => τ ^ 2 * t ^ 2 / 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hquad, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_Ioi] at ht ⊢
        positivity
      have hcomp := (hslope.comp hquad_ne).const_mul (τ ^ 2)
      rw [mul_one] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_Ioi] at ht
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ht)
      have hτ2 : τ ^ 2 ≠ 0 := ne_of_gt hτpos
      simp only [Function.comp_apply, zero_add, Real.exp_zero, smul_eq_mul]
      field_simp
  have hlim_lhs : Filter.Tendsto
      (fun t : ℝ => (ProbabilityTheory.mgf Y μ t - 1) / (t ^ 2 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ ω, Y ω ^ 2 ∂μ)) := by
    have hGt : Filter.Tendsto (fun t : ℝ => (∫ ω, Y ω ^ 2 ∂μ) + 2 * t * G t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ ω, Y ω ^ 2 ∂μ)) := by
      have h1 : Filter.Tendsto (fun t : ℝ => 2 * t * G t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * 0 * G 0)) := by
        exact (((tendsto_const_nhds.mul Filter.tendsto_id).mul hG.continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds)
      simpa using tendsto_const_nhds.add h1
    refine hGt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Set.mem_Ioi] at ht
    have ht2 : t ≠ 0 := ne_of_gt ht
    have hdt := hdecomp t
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hmgf0, hmgf1, hmgf2, smul_eq_mul] at hdt
    rw [hdt]
    norm_num [Nat.factorial]
    field_simp
    ring
  have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (ProbabilityTheory.mgf Y μ t - 1) / (t ^ 2 / 2) ≤
        (Real.exp (τ ^ 2 * t ^ 2 / 2) - 1) / (t ^ 2 / 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Set.mem_Ioi] at ht
    have hb := hY.mgf_le t
    rw [subG_nnreal_coe] at hb
    have hpos : 0 < t ^ 2 / 2 := by positivity
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle

def claim_3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (Y : Ω → ℝ) (τ : ℝ),
    0 ≤ τ → SubG Y μ τ → ProbabilityTheory.variance Y μ ≤ τ ^ 2

theorem prove_claim_3 : claim_3 := by
  intro Ω _ μ _ Y τ _ hY
  have hmeas : AEMeasurable Y μ := (hY.memLp 1).aestronglyMeasurable.aemeasurable
  rw [ProbabilityTheory.variance_of_integral_eq_zero hmeas (subG_integral_eq_zero hY)]
  exact subG_integral_sq_le hY

/-! ### Fact 2.8 (Subgaussian Moments) -/

theorem nat_ceil_div_two (k : ℕ) : Nat.ceil ((k : ℝ) / 2) = (k + 1) / 2 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (m + m + 1) / 2 = m by omega]
    have h1 : ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
    rw [h1, Nat.ceil_natCast]
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    rw [Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> linarith

theorem gamma_add_one_add_half_le_factorial (m : ℕ) :
    Real.Gamma ((m : ℝ) + 1 + 1 / 2) ≤ ((m + 1).factorial : ℝ) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Nat.factorial_one, Nat.cast_one]
    have h1 : (1 : ℝ) + 1 / 2 = 1 / 2 + 1 := by ring
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hsqrt : Real.sqrt Real.pi ≤ 2 := by
      calc Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (le_of_lt Real.pi_lt_four)
        _ = 2 := by norm_num
    linarith
  | succ m ih =>
    have h1 : ((m + 1 : ℕ) : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 + 1 / 2) + 1 := by push_cast; ring
    rw [h1, Real.Gamma_add_one (by positivity)]
    rw [Nat.factorial_succ]
    push_cast
    have hpos : 0 ≤ Real.Gamma ((m : ℝ) + 1 + 1 / 2) := Real.Gamma_nonneg_of_nonneg (by positivity)
    calc ((m : ℝ) + 1 + 1 / 2) * Real.Gamma ((m : ℝ) + 1 + 1 / 2)
        ≤ ((m : ℝ) + 2) * Real.Gamma ((m : ℝ) + 1 + 1 / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos
      _ ≤ ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((m : ℝ) + 1 + 1) * ((m + 1).factorial : ℝ) := by ring

def claim_4 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (Y : Ω → ℝ) (τ : ℝ) (k : ℕ),
    0 ≤ τ → SubG Y μ τ →
      (∫ ω, Y ω ^ k ∂μ) ≤
        ((Nat.ceil ((k : ℝ) / 2)).factorial : ℝ) *
          (2 : ℝ) ^ (Nat.ceil ((k : ℝ) / 2) + 1) * τ ^ k

theorem subG_abs_moment_le {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {Y : Ω → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hY : SubG Y μ τ) (k : ℕ) :
    (∫ ω, |Y ω| ^ k ∂μ) ≤
      ((Nat.ceil ((k : ℝ) / 2)).factorial : ℝ) *
        (2 : ℝ) ^ (Nat.ceil ((k : ℝ) / 2) + 1) * τ ^ k := by
  rw [nat_ceil_div_two]
  cases k with
  | zero =>
    simp
  | succ n =>
    set k := n + 1 with hk_def
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    by_cases hτ0 : τ = 0
    · subst hτ0
      have hY0 : ProbabilityTheory.HasSubgaussianMGF Y 0 μ := by simpa [SubG] using hY
      have hae : Y =ᵐ[μ] 0 := hY0.ae_eq_zero_of_hasSubgaussianMGF_zero
      have hpow0 : (fun ω => |Y ω| ^ k) =ᵐ[μ] 0 := by
        filter_upwards [hae] with ω hω
        simp [hω]
      rw [MeasureTheory.integral_congr_ae hpow0]
      simp
    · have hτpos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
      have hmeasY : AEMeasurable Y μ := (hY.memLp 1).aestronglyMeasurable.aemeasurable
      have hmeasAbs : AEMeasurable (fun ω => |Y ω|) μ := hmeasY.norm
      have hmeasPow : MeasureTheory.AEStronglyMeasurable (fun ω => |Y ω| ^ k) μ :=
        (hmeasAbs.pow_const k).aestronglyMeasurable
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall (fun ω => by positivity)) hmeasPow]
      have hpow_rpow : (fun ω => ENNReal.ofReal (|Y ω| ^ k)) =
          (fun ω => ENNReal.ofReal (|Y ω| ^ (k : ℝ))) := by
        ext ω; rw [Real.rpow_natCast]
      rw [hpow_rpow, MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul μ
        (Filter.Eventually.of_forall (fun ω => abs_nonneg _)) hmeasAbs hk_pos]
      have htail : ∀ t : ℝ, 0 < t →
          μ {ω | t ≤ |Y ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * τ ^ 2))) := by
        intro t ht
        have hsub : {ω | t ≤ |Y ω|} ⊆ {ω | t ≤ Y ω} ∪ {ω | t ≤ -Y ω} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
          rcases le_total 0 (Y ω) with h | h
          · left; rwa [abs_of_nonneg h] at hω
          · right; rwa [abs_of_nonpos h] at hω
        have h1 := ProbabilityTheory.HasSubgaussianMGF.measure_ge_le hY (ε := t) (le_of_lt ht)
        have h2 := ProbabilityTheory.HasSubgaussianMGF.measure_ge_le
          (ProbabilityTheory.HasSubgaussianMGF.neg hY) (ε := t) (le_of_lt ht)
        rw [subG_nnreal_coe] at h1 h2
        calc μ {ω | t ≤ |Y ω|}
            ≤ μ ({ω | t ≤ Y ω} ∪ {ω | t ≤ -Y ω}) := MeasureTheory.measure_mono hsub
          _ ≤ μ {ω | t ≤ Y ω} + μ {ω | t ≤ -Y ω} := MeasureTheory.measure_union_le _ _
          _ = ENNReal.ofReal (μ.real {ω | t ≤ Y ω}) + ENNReal.ofReal (μ.real {ω | t ≤ -Y ω}) := by
              rw [MeasureTheory.ofReal_measureReal, MeasureTheory.ofReal_measureReal]
          _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * τ ^ 2))) +
                ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * τ ^ 2))) :=
              add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
          _ = ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * τ ^ 2))) := by
              rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
              congr 1; ring
      set b : ℝ := 1 / (2 * τ ^ 2) with hb_def
      have hb_pos : 0 < b := by positivity
      have hlint_le :
          ∫⁻ (t : ℝ) in Set.Ioi 0, μ {ω | t ≤ |Y ω|} * ENNReal.ofReal (t ^ ((k : ℝ) - 1)) ≤
            ∫⁻ (t : ℝ) in Set.Ioi 0,
              ENNReal.ofReal (2 * (t ^ ((k : ℝ) - 1) * Real.exp (-b * t ^ 2))) := by
        refine MeasureTheory.lintegral_mono_ae ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        simp only [Set.mem_Ioi] at ht
        have hmul := mul_le_mul_of_nonneg_right (htail t ht) (zero_le (a := ENNReal.ofReal (t ^ ((k : ℝ) - 1))))
        refine hmul.trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have harg : -t ^ 2 / (2 * τ ^ 2) = -b * t ^ 2 := by rw [hb_def]; ring
        rw [harg]; ring
      have hint_g : MeasureTheory.IntegrableOn
          (fun t : ℝ => 2 * (t ^ ((k : ℝ) - 1) * Real.exp (-b * t ^ 2)))
          (Set.Ioi 0) MeasureTheory.volume := by
        have h := integrableOn_rpow_mul_exp_neg_mul_sq hb_pos (s := (k : ℝ) - 1) (by linarith)
        exact h.const_mul 2
      have hlint_eq :
          ∫⁻ (t : ℝ) in Set.Ioi 0,
              ENNReal.ofReal (2 * (t ^ ((k : ℝ) - 1) * Real.exp (-b * t ^ 2))) =
            ENNReal.ofReal (∫ (t : ℝ) in Set.Ioi 0,
              2 * (t ^ ((k : ℝ) - 1) * Real.exp (-b * t ^ 2))) := by
        symm
        refine MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_g ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        simp only [Set.mem_Ioi] at ht
        positivity
      have hint_val :
          ∫ (t : ℝ) in Set.Ioi 0, 2 * (t ^ ((k : ℝ) - 1) * Real.exp (-b * t ^ 2)) =
            2 * (b ^ (-(k : ℝ) / 2) * (1 / 2) * Real.Gamma ((k : ℝ) / 2)) := by
        rw [MeasureTheory.integral_const_mul]
        congr 1
        have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (k : ℝ) - 1) (b := b)
          (by norm_num) (by linarith) hb_pos
        have hrw : (fun x : ℝ => x ^ ((k : ℝ) - 1) * Real.exp (-b * x ^ (2 : ℝ))) =
            (fun x : ℝ => x ^ ((k : ℝ) - 1) * Real.exp (-b * x ^ 2)) := by
          ext x; rw [Real.rpow_two]
        rw [hrw] at h
        rw [h]
        have h1 : -(((k : ℝ) - 1) + 1) / 2 = -(k : ℝ) / 2 := by ring
        have h2 : (((k : ℝ) - 1) + 1) / 2 = (k : ℝ) / 2 := by ring
        rw [h1, h2]
      have htot_le :
          (ENNReal.ofReal (k : ℝ) *
            ∫⁻ (t : ℝ) in Set.Ioi 0, μ {ω | t ≤ |Y ω|} * ENNReal.ofReal (t ^ ((k : ℝ) - 1))).toReal ≤
            (k : ℝ) * (2 * (b ^ (-(k : ℝ) / 2) * (1 / 2) * Real.Gamma ((k : ℝ) / 2))) := by
        have h1 : ENNReal.ofReal (k : ℝ) *
              ∫⁻ (t : ℝ) in Set.Ioi 0, μ {ω | t ≤ |Y ω|} * ENNReal.ofReal (t ^ ((k : ℝ) - 1)) ≤
            ENNReal.ofReal ((k : ℝ) *
              (2 * (b ^ (-(k : ℝ) / 2) * (1 / 2) * Real.Gamma ((k : ℝ) / 2)))) := by
          calc ENNReal.ofReal (k : ℝ) *
                ∫⁻ (t : ℝ) in Set.Ioi 0, μ {ω | t ≤ |Y ω|} * ENNReal.ofReal (t ^ ((k : ℝ) - 1))
              ≤ ENNReal.ofReal (k : ℝ) *
                ∫⁻ (t : ℝ) in Set.Ioi 0,
                  ENNReal.ofReal (2 * (t ^ ((k : ℝ) - 1) * Real.exp (-b * t ^ 2))) :=
                mul_le_mul_of_nonneg_left hlint_le (zero_le (a := ENNReal.ofReal (k : ℝ)))
            _ = ENNReal.ofReal (k : ℝ) *
                ENNReal.ofReal (2 * (b ^ (-(k : ℝ) / 2) * (1 / 2) * Real.Gamma ((k : ℝ) / 2))) := by
                rw [hlint_eq, hint_val]
            _ = ENNReal.ofReal ((k : ℝ) *
                  (2 * (b ^ (-(k : ℝ) / 2) * (1 / 2) * Real.Gamma ((k : ℝ) / 2)))) := by
                rw [← ENNReal.ofReal_mul (le_of_lt hk_pos)]
        have hnn : 0 ≤ (k : ℝ) * (2 * (b ^ (-(k : ℝ) / 2) * (1 / 2) * Real.Gamma ((k : ℝ) / 2))) := by
          have hg := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) / 2)
          positivity
        calc _ ≤ (ENNReal.ofReal ((k : ℝ) *
                  (2 * (b ^ (-(k : ℝ) / 2) * (1 / 2) * Real.Gamma ((k : ℝ) / 2))))).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          _ = _ := ENNReal.toReal_ofReal hnn
      refine htot_le.trans ?_
      have hb_rpow : b ^ (-(k : ℝ) / 2) = (2 : ℝ) ^ ((k : ℝ) / 2) * τ ^ k := by
        rw [hb_def, one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
        rw [show -(-(k : ℝ) / 2) = (k : ℝ) / 2 by ring]
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast τ 2, ← Real.rpow_mul (le_of_lt hτpos)]
        rw [show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
      have hgamma_step : (k : ℝ) * (2 * (b ^ (-(k : ℝ) / 2) * (1 / 2) * Real.Gamma ((k : ℝ) / 2))) =
          2 * (2 : ℝ) ^ ((k : ℝ) / 2) * τ ^ k * Real.Gamma ((k : ℝ) / 2 + 1) := by
        rw [hb_rpow, Real.Gamma_add_one (by positivity)]
        ring
      rw [hgamma_step]
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm_eq : k = 2 * m := by omega
        have hm_pos : 1 ≤ m := by omega
        rw [show (k + 1) / 2 = m by omega]
        have hk2 : (k : ℝ) / 2 = (m : ℝ) := by rw [hm_eq]; push_cast; ring
        rw [hk2, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, pow_succ]
        ring_nf
        exact le_rfl
      · have hm_eq : k = 2 * m + 1 := by omega
        rw [show (k + 1) / 2 = m + 1 by omega]
        have hk2 : (k : ℝ) / 2 + 1 = (m : ℝ) + 1 + 1 / 2 := by rw [hm_eq]; push_cast; ring
        have h2le : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ (m + 1) := by
          rw [← Real.rpow_natCast (2 : ℝ) (m + 1)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [hm_eq]; push_cast; linarith
        have hgam := gamma_add_one_add_half_le_factorial m
        rw [hk2]
        have hgam_nn : 0 ≤ Real.Gamma ((m : ℝ) + 1 + 1 / 2) :=
          Real.Gamma_nonneg_of_nonneg (by positivity)
        calc 2 * (2 : ℝ) ^ ((k : ℝ) / 2) * τ ^ k * Real.Gamma ((m : ℝ) + 1 + 1 / 2)
            ≤ 2 * (2 : ℝ) ^ (m + 1) * τ ^ k * Real.Gamma ((m : ℝ) + 1 + 1 / 2) := by
              gcongr
          _ ≤ 2 * (2 : ℝ) ^ (m + 1) * τ ^ k * ((m + 1).factorial : ℝ) := by
              gcongr
          _ = ((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1 + 1) * τ ^ k := by
              rw [pow_succ]; ring

theorem prove_claim_4 : claim_4 := by
  intro Ω _ μ _ Y τ k hτ hY
  have hint_abs : MeasureTheory.Integrable (fun ω => |Y ω| ^ k) μ := by
    have hm := hY.memLp k
    simpa [Real.norm_eq_abs] using MeasureTheory.MemLp.integrable_norm_pow' (p := k) hm
  have hint_pow : MeasureTheory.Integrable (fun ω => Y ω ^ k) μ := by
    refine hint_abs.mono' ((hY.memLp 1).aestronglyMeasurable.pow k) ?_
    filter_upwards with ω
    simp [Real.norm_eq_abs]
  calc (∫ ω, Y ω ^ k ∂μ)
      ≤ ∫ ω, |Y ω| ^ k ∂μ := by
        refine MeasureTheory.integral_mono hint_pow hint_abs (fun ω => ?_)
        calc Y ω ^ k ≤ |Y ω ^ k| := le_abs_self _
          _ = |Y ω| ^ k := abs_pow _ _
    _ ≤ _ := subG_abs_moment_le hτ hY k

/-! ### Lemma 2.9 (Sum of Subgaussians) -/

def claim_5 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsZeroOrProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (cY : ℕ → NNReal)
    (𝔽 : MeasureTheory.Filtration ℕ mΩ) (n : ℕ),
    MeasureTheory.StronglyAdapted 𝔽 Y →
    ProbabilityTheory.HasSubgaussianMGF (Y 0) (cY 0) μ →
    (∀ i, i < n - 1 →
      ProbabilityTheory.HasCondSubgaussianMGF (𝔽 i) (𝔽.le i) (Y (i + 1)) (cY (i + 1)) (μ := μ)) →
    ProbabilityTheory.HasSubgaussianMGF (fun ω => ∑ i ∈ Finset.range n, Y i ω)
      (∑ i ∈ Finset.range n, cY i) μ

theorem prove_claim_5 : claim_5 := by
  intro Ω mΩ _ μ _ Y cY 𝔽 n hadapt h0 hcond
  exact ProbabilityTheory.HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF (Y := Y)
    (cY := cY) (ℱ := 𝔽) hadapt h0 n hcond


/-! ### Lemma 2.10 (Expected Product with Exponential in Subgaussian) -/

def claim_6 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (X Y : Ω → ℝ) (τ : ℝ),
    MeasureTheory.Integrable X μ →
    MeasureTheory.Integrable (fun ω => X ω * Real.exp (Y ω)) μ →
    MeasureTheory.Integrable (fun ω => X ω ^ 2) μ →
    0 < τ → τ ≤ 1 / 3 → SubG Y μ τ →
    ((∫ ω, X ω * Real.exp (Y ω) ∂μ) ≤
        (∫ ω, X ω ∂μ) + Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * (τ + 3 * τ ^ 2)) ∧
      ((∫ ω, X ω ∂μ) + Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * (τ + 3 * τ ^ 2) ≤
        (∫ ω, X ω ∂μ) +
          (Real.sqrt (ProbabilityTheory.variance X μ) + (∫ ω, X ω ∂μ)) *
            (τ + 3 * τ ^ 2))

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  have hsg : SubG (fun _ : Unit => (0 : ℝ)) (MeasureTheory.Measure.dirac ()) (1 / 3) := by
    have h0 := ProbabilityTheory.HasSubgaussianMGF.zero (μ := MeasureTheory.Measure.dirac ())
    refine ProbabilityTheory.HasSubgaussianMGF.mk (fun t => by simp)
      (fun t => ?_)
    have hm := h0.mgf_le t
    refine hm.trans ?_
    apply Real.exp_le_exp.mpr
    rw [subG_nnreal_coe]
    simp only [NNReal.coe_zero, zero_mul, zero_div]
    positivity
  have hc := h Unit (MeasureTheory.Measure.dirac ()) (fun _ => (-1 : ℝ)) (fun _ => (0 : ℝ)) (1 / 3)
    (MeasureTheory.integrable_const (-1))
    (by simp)
    (by simp)
    (by norm_num) (by norm_num) hsg
  have hsecond := hc.2
  have hv : (ProbabilityTheory.evariance (fun _ : Unit => (-1 : ℝ))
      (MeasureTheory.Measure.dirac ())).toReal = 0 := by
    have hzero : ProbabilityTheory.evariance (fun _ : Unit => (-1 : ℝ))
        (MeasureTheory.Measure.dirac ()) = 0 := by
      simp [ProbabilityTheory.evariance]
    rw [hzero]
    simp
  simp only [ProbabilityTheory.variance] at hsecond
  rw [hv] at hsecond
  norm_num at hsecond

/-! ### Sharp Subgaussian Exponential Bound & Lemma 2.10 (intended) -/

theorem nonneg_of_deriv_nonneg_Ici {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ u : ℝ, HasDerivAt f (f' u) u) (hnn : ∀ u : ℝ, 0 ≤ u → 0 ≤ f' u) :
    ∀ u : ℝ, 0 ≤ u → 0 ≤ f u := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (fun x _ => (hd x).continuousAt.continuousWithinAt)
    · exact (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      exact hnn x (le_of_lt hx)
  intro u hu
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) hu hu)

theorem hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (c * y)) (c * Real.exp (c * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => c * y) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  exact (h1.exp).congr_deriv (by ring)

theorem hasDerivAt_exp_neg_mul (c x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-(c * y))) (-c * Real.exp (-(c * x))) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(c * y)) (-c) x := by
    have h0 : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    exact h0.fun_neg
  exact (h1.exp).congr_deriv (by ring)

theorem hasDerivAt_two_add_mul_exp (a x : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * (a + y) * Real.exp y) (2 * (a + 1 + x) * Real.exp x) x := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * (a + y)) 2 x := by
    simpa using ((hasDerivAt_const x a).fun_add (hasDerivAt_id x)).const_mul (2 : ℝ)
  exact (h1.fun_mul (Real.hasDerivAt_exp x)).congr_deriv (by ring)

theorem exp_rem_step4 {t x : ℝ} (ht : 6 ≤ t) (hx : 0 ≤ x) :
    0 ≤ 4 * (Real.exp (t * x) + Real.exp (-(t * x))) -
      (16 * Real.exp (2 * x) - 2 * (5 + x) * Real.exp x) := by
  have hcosh : Real.exp (6 * x) + Real.exp (-(6 * x)) ≤
      Real.exp (t * x) + Real.exp (-(t * x)) := by
    have h1 : Real.exp (6 * x) ≤ Real.exp (t * x) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-(t * x) - 6 * x) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hm1 : Real.exp (t * x) * Real.exp (-(t * x) - 6 * x) = Real.exp (-(6 * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm2 : Real.exp (6 * x) * Real.exp (-(t * x) - 6 * x) = Real.exp (-(t * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  set z : ℝ := Real.exp x with hz_def
  have hz1 : 1 ≤ z := Real.one_le_exp hx
  have hz_pos : 0 < z := by linarith
  set w : ℝ := z - 1 with hw_def
  have hw : 0 ≤ w := by linarith
  have hz_eq : z = w + 1 := by linarith
  have hpoly : 0 ≤ 4 * z ^ 12 + 4 - 16 * z ^ 8 + 10 * z ^ 7 := by
    rw [hz_eq]
    have hexp : 4 * (w + 1) ^ 12 + 4 - 16 * (w + 1) ^ 8 + 10 * (w + 1) ^ 7 =
        (26 * (w - 5 / 26) ^ 2 + 27 / 26) +
          (334 * w ^ 3 + 1210 * w ^ 4 + 2482 * w ^ 5 + 3318 * w ^ 6 +
            3050 * w ^ 7 + 1964 * w ^ 8 + 880 * w ^ 9 + 264 * w ^ 10 +
            48 * w ^ 11 + 4 * w ^ 12) := by ring
    rw [hexp]
    positivity
  have he6 : Real.exp (6 * x) = z ^ 6 := by rw [hz_def, ← Real.exp_nat_mul]; norm_num
  have hen6 : Real.exp (-(6 * x)) = (z ^ 6)⁻¹ := by rw [Real.exp_neg, he6]
  have he2 : Real.exp (2 * x) = z ^ 2 := by rw [hz_def, ← Real.exp_nat_mul]; norm_num
  have hbase : 16 * Real.exp (2 * x) - 10 * Real.exp x ≤
      4 * (Real.exp (6 * x) + Real.exp (-(6 * x))) := by
    rw [he6, hen6, he2, ← hz_def]
    have hz6_pos : 0 < z ^ 6 := by positivity
    have hinv : (z ^ 6)⁻¹ * z ^ 6 = 1 := inv_mul_cancel₀ (ne_of_gt hz6_pos)
    have hmul : (16 * z ^ 2 - 10 * z) * z ^ 6 ≤ 4 * (z ^ 6 + (z ^ 6)⁻¹) * z ^ 6 := by
      calc (16 * z ^ 2 - 10 * z) * z ^ 6 = 16 * z ^ 8 - 10 * z ^ 7 := by ring
        _ ≤ 4 * z ^ 12 + 4 := by linarith
        _ = 4 * (z ^ 6 * z ^ 6 + 1) := by ring
        _ = 4 * (z ^ 6 * z ^ 6 + (z ^ 6)⁻¹ * z ^ 6) := by rw [hinv]
        _ = 4 * (z ^ 6 + (z ^ 6)⁻¹) * z ^ 6 := by ring
    exact le_of_mul_le_mul_right hmul hz6_pos
  have hxexp : 0 ≤ 2 * x * Real.exp x := by positivity
  linarith

theorem exp_rem_step3 {t x : ℝ} (ht : 6 ≤ t) (hx : 0 ≤ x) :
    0 ≤ (4 / t) * (Real.exp (t * x) - Real.exp (-(t * x))) -
      (8 * Real.exp (2 * x) - 2 * (4 + x) * Real.exp x) := by
  have ht_ne : t ≠ 0 := by linarith
  refine nonneg_of_deriv_nonneg_Ici
    (f := fun y => (4 / t) * (Real.exp (t * y) - Real.exp (-(t * y))) -
      (8 * Real.exp (2 * y) - 2 * (4 + y) * Real.exp y))
    (f' := fun y => 4 * (Real.exp (t * y) + Real.exp (-(t * y))) -
      (16 * Real.exp (2 * y) - 2 * (5 + y) * Real.exp y))
    (by norm_num) (fun y => ?_) (fun y hy => exp_rem_step4 ht hy) x hx
  have h1 := ((hasDerivAt_exp_mul t y).fun_sub (hasDerivAt_exp_neg_mul t y)).const_mul (4 / t)
  have h2 := ((hasDerivAt_exp_mul 2 y).const_mul 8).fun_sub (hasDerivAt_two_add_mul_exp 4 y)
  exact (h1.fun_sub h2).congr_deriv (by field_simp; ring)

theorem exp_rem_step2 {t x : ℝ} (ht : 6 ≤ t) (hx : 0 ≤ x) :
    0 ≤ (4 / t ^ 2) * (Real.exp (t * x) + Real.exp (-(t * x)) - 2) -
      (4 * Real.exp (2 * x) - 2 * (3 + x) * Real.exp x + 2) := by
  have ht_ne : t ≠ 0 := by linarith
  refine nonneg_of_deriv_nonneg_Ici
    (f := fun y => (4 / t ^ 2) * (Real.exp (t * y) + Real.exp (-(t * y)) - 2) -
      (4 * Real.exp (2 * y) - 2 * (3 + y) * Real.exp y + 2))
    (f' := fun y => (4 / t) * (Real.exp (t * y) - Real.exp (-(t * y))) -
      (8 * Real.exp (2 * y) - 2 * (4 + y) * Real.exp y))
    (by norm_num) (fun y => ?_) (fun y hy => exp_rem_step3 ht hy) x hx
  have h1 := (((hasDerivAt_exp_mul t y).fun_add (hasDerivAt_exp_neg_mul t y)).fun_sub
    (hasDerivAt_const y (2 : ℝ))).const_mul (4 / t ^ 2)
  have h2 := (((hasDerivAt_exp_mul 2 y).const_mul 4).fun_sub
    (hasDerivAt_two_add_mul_exp 3 y)).fun_add (hasDerivAt_const y (2 : ℝ))
  exact (h1.fun_sub h2).congr_deriv (by field_simp; ring)

theorem exp_rem_step1 {t x : ℝ} (ht : 6 ≤ t) (hx : 0 ≤ x) :
    0 ≤ (4 / t ^ 3) * (Real.exp (t * x) - Real.exp (-(t * x)) - 2 * t * x) -
      (2 * Real.exp (2 * x) - 2 * (2 + x) * Real.exp x + 2 * (1 + x)) := by
  have ht_ne : t ≠ 0 := by linarith
  refine nonneg_of_deriv_nonneg_Ici
    (f := fun y => (4 / t ^ 3) * (Real.exp (t * y) - Real.exp (-(t * y)) - 2 * t * y) -
      (2 * Real.exp (2 * y) - 2 * (2 + y) * Real.exp y + 2 * (1 + y)))
    (f' := fun y => (4 / t ^ 2) * (Real.exp (t * y) + Real.exp (-(t * y)) - 2) -
      (4 * Real.exp (2 * y) - 2 * (3 + y) * Real.exp y + 2))
    (by norm_num) (fun y => ?_) (fun y hy => exp_rem_step2 ht hy) x hx
  have hlin : HasDerivAt (fun z : ℝ => 2 * t * z) (2 * t) y := by
    simpa using (hasDerivAt_id y).const_mul (2 * t)
  have h1 := (((hasDerivAt_exp_mul t y).fun_sub (hasDerivAt_exp_neg_mul t y)).fun_sub
    hlin).const_mul (4 / t ^ 3)
  have h2 := (((hasDerivAt_exp_mul 2 y).const_mul 2).fun_sub
    (hasDerivAt_two_add_mul_exp 2 y)).fun_add
    (((hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_id y)).const_mul 2)
  exact (h1.fun_sub h2).congr_deriv (by field_simp; ring)

theorem exp_sub_one_sub_sq_le_nonneg {t u : ℝ} (ht : 6 ≤ t) (hu : 0 ≤ u) :
    (Real.exp u - 1 - u) ^ 2 ≤ (4 / t ^ 4) * (Real.exp (t * u) + Real.exp (-(t * u)) - 2) := by
  have ht_ne : t ≠ 0 := by linarith
  have hf0 : 0 ≤ (4 / t ^ 4) * (Real.exp (t * u) + Real.exp (-(t * u)) - 2 - t ^ 2 * u ^ 2) -
      (Real.exp u - 1 - u) ^ 2 := by
    refine nonneg_of_deriv_nonneg_Ici
      (f := fun y => (4 / t ^ 4) * (Real.exp (t * y) + Real.exp (-(t * y)) - 2 - t ^ 2 * y ^ 2) -
        (Real.exp y - 1 - y) ^ 2)
      (f' := fun y => (4 / t ^ 3) * (Real.exp (t * y) - Real.exp (-(t * y)) - 2 * t * y) -
        (2 * Real.exp (2 * y) - 2 * (2 + y) * Real.exp y + 2 * (1 + y)))
      (by norm_num) (fun y => ?_) (fun y hy => exp_rem_step1 ht hy) u hu
    have hsqy : HasDerivAt (fun z : ℝ => t ^ 2 * z ^ 2) (2 * t ^ 2 * y) y := by
      have hp : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      exact (hp.const_mul (t ^ 2)).congr_deriv (by ring)
    have h1 := ((((hasDerivAt_exp_mul t y).fun_add (hasDerivAt_exp_neg_mul t y)).fun_sub
      (hasDerivAt_const y (2 : ℝ))).fun_sub hsqy).const_mul (4 / t ^ 4)
    have hbase : HasDerivAt (fun z : ℝ => Real.exp z - 1 - z) (Real.exp y - 1) y := by
      simpa using ((Real.hasDerivAt_exp y).fun_sub (hasDerivAt_const y (1 : ℝ))).fun_sub
        (hasDerivAt_id y)
    have h2 : HasDerivAt (fun z : ℝ => (Real.exp z - 1 - z) ^ 2)
        (2 * (Real.exp y - 1 - y) * (Real.exp y - 1)) y := by
      exact (hbase.fun_pow 2).congr_deriv (by ring)
    refine (h1.fun_sub h2).congr_deriv ?_
    have h2y : Real.exp (2 * y) = Real.exp y * Real.exp y := by rw [← Real.exp_add]; congr 1; ring
    rw [h2y]
    field_simp
    ring
  have hdrop : 0 ≤ (4 / t ^ 4) * (t ^ 2 * u ^ 2) := by positivity
  linarith

theorem exp_sub_one_sub_sq_le_all {t y : ℝ} (ht : 6 ≤ t) :
    (Real.exp y - 1 - y) ^ 2 ≤ (4 / t ^ 4) * (Real.exp (t * y) + Real.exp (-(t * y)) - 2) := by
  rcases le_total 0 y with hy | hy
  · exact exp_sub_one_sub_sq_le_nonneg ht hy
  · set u := -y with hu_def
    have hu : 0 ≤ u := by linarith
    have h0 : 0 ≤ Real.exp y - 1 - y := by linarith [Real.add_one_le_exp y]
    have hcmp : Real.exp y - 1 - y ≤ Real.exp u - 1 - u := by
      have hsinh : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp x - Real.exp (-x) - 2 * x := by
        refine nonneg_of_deriv_nonneg_Ici
          (f := fun z => Real.exp z - Real.exp (-z) - 2 * z)
          (f' := fun z => Real.exp z + Real.exp (-z) - 2)
          (by norm_num) (fun x => ?_) (fun x _ => ?_)
        · have hd1 := Real.hasDerivAt_exp x
          have hd2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-x)) x := by
            have hneg : HasDerivAt (fun z : ℝ => -z) (-1) x := (hasDerivAt_id x).fun_neg
            exact (hneg.exp).congr_deriv (by ring)
          have hd3 : HasDerivAt (fun z : ℝ => 2 * z) 2 x := by
            simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
          exact ((hd1.fun_sub hd2).fun_sub hd3).congr_deriv (by ring)
        · have hm : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
          nlinarith [sq_nonneg (Real.exp x - 1), Real.exp_pos x, Real.exp_pos (-x)]
      have hs := hsinh u hu
      rw [show -u = y by linarith] at hs
      linarith
    have hsq : (Real.exp y - 1 - y) ^ 2 ≤ (Real.exp u - 1 - u) ^ 2 := by nlinarith
    have hne : Real.exp (t * u) + Real.exp (-(t * u)) - 2 =
        Real.exp (t * y) + Real.exp (-(t * y)) - 2 := by
      have h1 : t * u = -(t * y) := by rw [hu_def]; ring
      rw [h1, neg_neg]; ring
    rw [← hne]
    exact hsq.trans (exp_sub_one_sub_sq_le_nonneg ht hu)

theorem subG_integral_exp_rem_sq_le {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {Y : Ω → ℝ} {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ3 : τ ≤ 1 / 3) (hY : SubG Y μ τ) :
    ∫ ω, (Real.exp (Y ω) - 1 - Y ω) ^ 2 ∂μ ≤ 4 * τ ^ 4 := by
  by_cases hτz : τ = 0
  · subst hτz
    have hY0 : ProbabilityTheory.HasSubgaussianMGF Y 0 μ := by simpa [SubG] using hY
    have hae : Y =ᵐ[μ] 0 := hY0.ae_eq_zero_of_hasSubgaussianMGF_zero
    have h0 : (fun ω => (Real.exp (Y ω) - 1 - Y ω) ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [MeasureTheory.integral_congr_ae h0]
    simp
  · have hτpos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτz)
    set t : ℝ := 2 / τ with ht_def
    have ht6 : 6 ≤ t := by
      rw [ht_def, le_div_iff₀ hτpos]
      linarith
    have hmeasY : MeasureTheory.AEStronglyMeasurable Y μ := (hY.memLp 1).aestronglyMeasurable
    have hint_rhs : MeasureTheory.Integrable
        (fun ω => (4 / t ^ 4) * (Real.exp (t * Y ω) + Real.exp (-(t * Y ω)) - 2)) μ := by
      have h1 := hY.integrable_exp_mul t
      have h2 : MeasureTheory.Integrable (fun ω => Real.exp (-(t * Y ω))) μ := by
        simpa [neg_mul] using hY.integrable_exp_mul (-t)
      exact ((h1.add h2).sub (MeasureTheory.integrable_const (2 : ℝ))).const_mul (4 / t ^ 4)
    have hint_lhs : MeasureTheory.Integrable (fun ω => (Real.exp (Y ω) - 1 - Y ω) ^ 2) μ := by
      refine hint_rhs.mono' ?_ ?_
      · exact (((Real.continuous_exp.comp_aestronglyMeasurable hmeasY).sub
          MeasureTheory.aestronglyMeasurable_const).sub hmeasY).pow 2
      · filter_upwards with ω
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact exp_sub_one_sub_sq_le_all ht6
    have hmono := MeasureTheory.integral_mono hint_lhs hint_rhs
      (fun ω => exp_sub_one_sub_sq_le_all (y := Y ω) ht6)
    have hrhs_eq : ∫ ω, (4 / t ^ 4) * (Real.exp (t * Y ω) + Real.exp (-(t * Y ω)) - 2) ∂μ =
        (4 / t ^ 4) * (ProbabilityTheory.mgf Y μ t + ProbabilityTheory.mgf Y μ (-t) - 2) := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      have h1 := hY.integrable_exp_mul t
      have h2 : MeasureTheory.Integrable (fun ω => Real.exp (-(t * Y ω))) μ := by
        simpa [neg_mul] using hY.integrable_exp_mul (-t)
      have hsub := MeasureTheory.integral_sub (h1.add h2) (MeasureTheory.integrable_const (2 : ℝ))
      have hadd := MeasureTheory.integral_add h1 h2
      have hconst : ∫ (_ : Ω), (2 : ℝ) ∂μ = 2 := by simp
      have hm1 : ∫ ω, Real.exp (t * Y ω) ∂μ = ProbabilityTheory.mgf Y μ t := rfl
      have hm2 : ∫ ω, Real.exp (-(t * Y ω)) ∂μ = ProbabilityTheory.mgf Y μ (-t) := by
        simp [ProbabilityTheory.mgf, neg_mul]
      calc ∫ ω, (Real.exp (t * Y ω) + Real.exp (-(t * Y ω)) - 2) ∂μ
          = (∫ ω, (Real.exp (t * Y ω) + Real.exp (-(t * Y ω))) ∂μ) - ∫ (_ : Ω), (2 : ℝ) ∂μ := hsub
        _ = (∫ ω, Real.exp (t * Y ω) ∂μ) + (∫ ω, Real.exp (-(t * Y ω)) ∂μ) - 2 := by rw [hadd, hconst]
        _ = ProbabilityTheory.mgf Y μ t + ProbabilityTheory.mgf Y μ (-t) - 2 := by rw [hm1, hm2]
    rw [hrhs_eq] at hmono
    have hm1 : ProbabilityTheory.mgf Y μ t ≤ Real.exp 2 := by
      have hm := hY.mgf_le t
      rw [subG_nnreal_coe, ht_def] at hm
      have harg : τ ^ 2 * (2 / τ) ^ 2 / 2 = 2 := by field_simp
      rwa [harg] at hm
    have hm2 : ProbabilityTheory.mgf Y μ (-t) ≤ Real.exp 2 := by
      have hm := hY.mgf_le (-t)
      rw [subG_nnreal_coe, ht_def] at hm
      have harg : τ ^ 2 * (-(2 / τ)) ^ 2 / 2 = 2 := by field_simp
      rwa [harg] at hm
    have hexp2 : Real.exp 2 ≤ 9 := by
      have he1 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]
      have hp1 := Real.exp_pos 1
      clear hmono hrhs_eq hm1 hm2 hint_lhs hint_rhs hmeasY hY
      nlinarith
    have hcoeff : 4 / t ^ 4 = τ ^ 4 / 4 := by
      rw [ht_def]; field_simp; ring
    have hstep : (4 / t ^ 4) * (ProbabilityTheory.mgf Y μ t + ProbabilityTheory.mgf Y μ (-t) - 2) ≤
        4 * τ ^ 4 := by
      rw [hcoeff]
      have hsum : ProbabilityTheory.mgf Y μ t + ProbabilityTheory.mgf Y μ (-t) - 2 ≤ 16 := by
        linarith
      have htau4 : 0 ≤ τ ^ 4 / 4 := by positivity
      calc (τ ^ 4 / 4) * (ProbabilityTheory.mgf Y μ t + ProbabilityTheory.mgf Y μ (-t) - 2)
          ≤ (τ ^ 4 / 4) * 16 := mul_le_mul_of_nonneg_left hsum htau4
        _ = 4 * τ ^ 4 := by ring
    exact hmono.trans hstep

theorem integral_mul_le_sqrt_sq_mul_sqrt_sq {Ω : Type} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {f g : Ω → ℝ}
    (hf : MeasureTheory.MemLp f 2 μ) (hg : MeasureTheory.MemLp g 2 μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have hint_fg : MeasureTheory.Integrable (fun ω => f ω * g ω) μ := hf.integrable_mul hg
  have hint_abs : MeasureTheory.Integrable (fun ω => |f ω| * |g ω|) μ :=
    hf.abs.integrable_mul hg.abs
  have h1 : ∫ ω, f ω * g ω ∂μ ≤ ∫ ω, |f ω| * |g ω| ∂μ := by
    refine MeasureTheory.integral_mono hint_fg hint_abs (fun ω => ?_)
    calc f ω * g ω ≤ |f ω * g ω| := le_abs_self _
      _ = |f ω| * |g ω| := abs_mul _ _
  have h2 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun ω => abs_nonneg (f ω)))
    (Filter.Eventually.of_forall (fun ω => abs_nonneg (g ω)))
    (by
      have h2e : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      rw [h2e]
      exact hf.abs)
    (by
      have h2e : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      rw [h2e]
      exact hg.abs)
  have hsq : ∀ (h : Ω → ℝ), (∫ ω, |h ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ ω, h ω ^ 2 ∂μ) := by
    intro h
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
    dsimp only
    rw [Real.rpow_two, sq_abs]
  rw [hsq f, hsq g] at h2
  exact h1.trans h2

theorem subG_expected_exp_sharp {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {X Y : Ω → ℝ} {τ : ℝ}
    (hX : MeasureTheory.Integrable X μ)
    (hX2 : MeasureTheory.Integrable (fun ω => X ω ^ 2) μ)
    (hτ0 : 0 ≤ τ) (hτ3 : τ ≤ 1 / 3) (hY : SubG Y μ τ) :
    ∫ ω, X ω * Real.exp (Y ω) ∂μ ≤
      (∫ ω, X ω ∂μ) + Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * (τ + 2 * τ ^ 2) := by
  have hX_mem2 : MeasureTheory.MemLp X 2 μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hX2
  have hY_mem2 : MeasureTheory.MemLp Y 2 μ := by simpa using hY.memLp 2
  have hR_mem2 : MeasureTheory.MemLp (fun ω => Real.exp (Y ω) - 1 - Y ω) 2 μ := by
    have he1 : MeasureTheory.MemLp (fun ω => Real.exp (1 * Y ω)) 2 μ := by
      simpa using hY.memLp_exp_mul 1 2
    have he : MeasureTheory.MemLp (fun ω => Real.exp (Y ω)) 2 μ := by simpa using he1
    exact (he.sub (MeasureTheory.memLp_const (1 : ℝ))).sub hY_mem2
  have hsplit : (fun ω => X ω * Real.exp (Y ω)) =
      (fun ω => X ω + X ω * Y ω + X ω * (Real.exp (Y ω) - 1 - Y ω)) := by
    ext ω; ring
  have hint_XY : MeasureTheory.Integrable (fun ω => X ω * Y ω) μ := hX_mem2.integrable_mul hY_mem2
  have hint_XR : MeasureTheory.Integrable (fun ω => X ω * (Real.exp (Y ω) - 1 - Y ω)) μ :=
    hX_mem2.integrable_mul hR_mem2
  have hsum_eq : ∫ ω, X ω * Real.exp (Y ω) ∂μ =
      (∫ ω, X ω ∂μ) + (∫ ω, X ω * Y ω ∂μ) + (∫ ω, X ω * (Real.exp (Y ω) - 1 - Y ω) ∂μ) := by
    have h1 := MeasureTheory.integral_add (hX.add hint_XY) hint_XR
    have h2 := MeasureTheory.integral_add hX hint_XY
    calc ∫ ω, X ω * Real.exp (Y ω) ∂μ
        = ∫ ω, (X ω + X ω * Y ω + X ω * (Real.exp (Y ω) - 1 - Y ω)) ∂μ := by rw [hsplit]
      _ = (∫ ω, (X ω + X ω * Y ω) ∂μ) + ∫ ω, X ω * (Real.exp (Y ω) - 1 - Y ω) ∂μ := h1
      _ = (∫ ω, X ω ∂μ) + (∫ ω, X ω * Y ω ∂μ) + ∫ ω, X ω * (Real.exp (Y ω) - 1 - Y ω) ∂μ := by rw [h2]
  rw [hsum_eq]
  have h1 := integral_mul_le_sqrt_sq_mul_sqrt_sq hX_mem2 hY_mem2
  have h2 := integral_mul_le_sqrt_sq_mul_sqrt_sq hX_mem2 hR_mem2
  have hY_sq : Real.sqrt (∫ ω, Y ω ^ 2 ∂μ) ≤ τ := by
    calc Real.sqrt (∫ ω, Y ω ^ 2 ∂μ) ≤ Real.sqrt (τ ^ 2) :=
          Real.sqrt_le_sqrt (subG_integral_sq_le hY)
      _ = τ := Real.sqrt_sq hτ0
  have hR_sq : Real.sqrt (∫ ω, (Real.exp (Y ω) - 1 - Y ω) ^ 2 ∂μ) ≤ 2 * τ ^ 2 := by
    calc Real.sqrt (∫ ω, (Real.exp (Y ω) - 1 - Y ω) ^ 2 ∂μ)
        ≤ Real.sqrt (4 * τ ^ 4) :=
          Real.sqrt_le_sqrt (subG_integral_exp_rem_sq_le hτ0 hτ3 hY)
      _ = Real.sqrt ((2 * τ ^ 2) ^ 2) := by congr 1; ring
      _ = 2 * τ ^ 2 := Real.sqrt_sq (by positivity)
  have hX_nn : 0 ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ) := Real.sqrt_nonneg _
  have hb1 : ∫ ω, X ω * Y ω ∂μ ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * τ :=
    h1.trans (mul_le_mul_of_nonneg_left hY_sq hX_nn)
  have hb2 : ∫ ω, X ω * (Real.exp (Y ω) - 1 - Y ω) ∂μ ≤
      Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * (2 * τ ^ 2) :=
    h2.trans (mul_le_mul_of_nonneg_left hR_sq hX_nn)
  linarith

def claim_7 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (X Y : Ω → ℝ) (τ : ℝ),
    MeasureTheory.Integrable X μ →
    MeasureTheory.Integrable (fun ω => X ω * Real.exp (Y ω)) μ →
    MeasureTheory.Integrable (fun ω => X ω ^ 2) μ →
    0 < τ → τ ≤ 1 / 3 → SubG Y μ τ →
    ((∫ ω, X ω * Real.exp (Y ω) ∂μ) ≤
        (∫ ω, X ω ∂μ) + Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * (τ + 3 * τ ^ 2)) ∧
      ((∫ ω, X ω ∂μ) + Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * (τ + 3 * τ ^ 2) ≤
        (∫ ω, X ω ∂μ) +
          (Real.sqrt (ProbabilityTheory.variance X μ) + |∫ ω, X ω ∂μ|) *
            (τ + 3 * τ ^ 2))

theorem prove_claim_7 : claim_7 := by
  intro Ω _ μ _ X Y τ hX _ hX2 hτ hτ3 hY
  have hX_mem2 : MeasureTheory.MemLp X 2 μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hX2
  constructor
  · have hsharp := subG_expected_exp_sharp hX hX2 (le_of_lt hτ) hτ3 hY
    have hnn : 0 ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ) := Real.sqrt_nonneg _
    have hle : τ + 2 * τ ^ 2 ≤ τ + 3 * τ ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hle hnn
    linarith
  · have hvar : ProbabilityTheory.variance X μ =
        (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 := by
      simpa using ProbabilityTheory.variance_eq_sub hX_mem2
    have hsq : ∫ ω, X ω ^ 2 ∂μ = ProbabilityTheory.variance X μ + (∫ ω, X ω ∂μ) ^ 2 := by
      linarith
    have hsqrt_le : Real.sqrt (∫ ω, X ω ^ 2 ∂μ) ≤
        Real.sqrt (ProbabilityTheory.variance X μ) + |∫ ω, X ω ∂μ| := by
      rw [hsq]
      calc Real.sqrt (ProbabilityTheory.variance X μ + (∫ ω, X ω ∂μ) ^ 2)
          ≤ Real.sqrt (ProbabilityTheory.variance X μ) + Real.sqrt ((∫ ω, X ω ∂μ) ^ 2) := by
            rw [Real.sqrt_le_left (by positivity)]
            have hv0 : 0 ≤ ProbabilityTheory.variance X μ := ProbabilityTheory.variance_nonneg X μ
            nlinarith [Real.sq_sqrt hv0, Real.sq_sqrt (sq_nonneg (∫ ω, X ω ∂μ)),
              Real.sqrt_nonneg (ProbabilityTheory.variance X μ),
              Real.sqrt_nonneg ((∫ ω, X ω ∂μ) ^ 2)]
        _ = Real.sqrt (ProbabilityTheory.variance X μ) + |∫ ω, X ω ∂μ| := by
            rw [Real.sqrt_sq_eq_abs]
    have hfac : 0 ≤ τ + 3 * τ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsqrt_le hfac
    linarith


/-! ### Discrete Measure Bridge -/

noncomputable def discreteMeasure {α : Type} [Fintype α] (p : α → ℝ) :
    @MeasureTheory.Measure α ⊤ :=
  letI : MeasurableSpace α := ⊤
  MeasureTheory.Measure.sum (fun a => ENNReal.ofReal (p a) • MeasureTheory.Measure.dirac a)

theorem discreteMeasure_isProb {α : Type} [Fintype α] {p : α → ℝ} (hp : IsProb p) :
    @MeasureTheory.IsProbabilityMeasure α ⊤ (discreteMeasure p) := by
  let _ : MeasurableSpace α := ⊤
  constructor
  change (MeasureTheory.Measure.sum (fun a => ENNReal.ofReal (p a) • MeasureTheory.Measure.dirac a))
    Set.univ = 1
  rw [MeasureTheory.Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply,
    MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp.1 a), hp.2, ENNReal.ofReal_one]

theorem discreteMeasure_integrable {α : Type} [Fintype α] {p : α → ℝ} (hp : IsProb p)
    (f : α → ℝ) :
    letI : MeasurableSpace α := ⊤
    MeasureTheory.Integrable f (discreteMeasure p) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have _ : MeasureTheory.IsProbabilityMeasure (discreteMeasure p) := discreteMeasure_isProb hp
  have hmeas : MeasureTheory.AEStronglyMeasurable f (discreteMeasure p) :=
    Measurable.aestronglyMeasurable (fun _ _ => trivial)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ a : α, ‖f a‖ ≤ C := by
    by_cases hne : (Finset.univ : Finset α).Nonempty
    · exact ⟨Finset.univ.sup' hne (fun a => ‖f a‖), fun a =>
        Finset.le_sup' (fun b => ‖f b‖) (Finset.mem_univ a)⟩
    · refine ⟨0, fun a => False.elim (hne ⟨a, Finset.mem_univ a⟩)⟩
  exact MeasureTheory.Integrable.of_bound hmeas C (Filter.Eventually.of_forall hC)

theorem integral_discreteMeasure {α : Type} [Fintype α] {p : α → ℝ} (hp : IsProb p)
    (f : α → ℝ) :
    (letI : MeasurableSpace α := ⊤; ∫ a, f a ∂(discreteMeasure p)) = ∑ a, p a * f a := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  change ∫ a, f a ∂(MeasureTheory.Measure.sum (fun b => ENNReal.ofReal (p b) •
    MeasureTheory.Measure.dirac b)) = ∑ a, p a * f a
  rw [MeasureTheory.integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [ENNReal.toReal_ofReal (hp.1 a), smul_eq_mul]

theorem subG_discreteMeasure_of_sum {α : Type} [Fintype α] {p : α → ℝ} (hp : IsProb p)
    {X : α → ℝ} {τ : ℝ}
    (hmgf : ∀ lam : ℝ, ∑ a, p a * Real.exp (lam * X a) ≤ Real.exp (lam ^ 2 * τ ^ 2 / 2)) :
    @SubG α ⊤ X (discreteMeasure p) τ := by
  let _ : MeasurableSpace α := ⊤
  refine ProbabilityTheory.HasSubgaussianMGF.mk
    (fun t => discreteMeasure_integrable hp (fun a => Real.exp (t * X a))) (fun t => ?_)
  change (∫ a, Real.exp (t * X a) ∂(discreteMeasure p)) ≤ Real.exp (↑(‖τ‖₊ ^ 2) * t ^ 2 / 2)
  rw [integral_discreteMeasure hp, subG_nnreal_coe]
  have h := hmgf t
  have harg : t ^ 2 * τ ^ 2 / 2 = τ ^ 2 * t ^ 2 / 2 := by ring
  rwa [harg] at h

theorem discrete_sum_sq_le_of_subG {α : Type} [Fintype α] {p : α → ℝ} (hp : IsProb p)
    {X : α → ℝ} {τ : ℝ}
    (hmgf : ∀ lam : ℝ, ∑ a, p a * Real.exp (lam * X a) ≤ Real.exp (lam ^ 2 * τ ^ 2 / 2)) :
    ∑ a, p a * X a ^ 2 ≤ τ ^ 2 := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasureTheory.IsProbabilityMeasure (discreteMeasure p) := discreteMeasure_isProb hp
  have hsg := subG_discreteMeasure_of_sum hp hmgf
  have h := @subG_integral_sq_le α ⊤ (discreteMeasure p) _ X τ hsg
  rwa [integral_discreteMeasure hp] at h

theorem discrete_abs_moment_le_of_subG {α : Type} [Fintype α] {p : α → ℝ} (hp : IsProb p)
    {X : α → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hmgf : ∀ lam : ℝ, ∑ a, p a * Real.exp (lam * X a) ≤ Real.exp (lam ^ 2 * τ ^ 2 / 2))
    (k : ℕ) :
    ∑ a, p a * |X a| ^ k ≤
      ((Nat.ceil ((k : ℝ) / 2)).factorial : ℝ) *
        (2 : ℝ) ^ (Nat.ceil ((k : ℝ) / 2) + 1) * τ ^ k := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasureTheory.IsProbabilityMeasure (discreteMeasure p) := discreteMeasure_isProb hp
  have hsg := subG_discreteMeasure_of_sum hp hmgf
  have h := @subG_abs_moment_le α ⊤ (discreteMeasure p) _ X τ hτ hsg k
  rwa [integral_discreteMeasure hp] at h

theorem discrete_expected_exp_sharp {α : Type} [Fintype α] {p : α → ℝ} (hp : IsProb p)
    {X Y : α → ℝ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ3 : τ ≤ 1 / 3)
    (hmgf : ∀ lam : ℝ, ∑ a, p a * Real.exp (lam * Y a) ≤ Real.exp (lam ^ 2 * τ ^ 2 / 2)) :
    ∑ a, p a * (X a * Real.exp (Y a)) ≤
      (∑ a, p a * X a) + Real.sqrt (∑ a, p a * X a ^ 2) * (τ + 2 * τ ^ 2) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasureTheory.IsProbabilityMeasure (discreteMeasure p) := discreteMeasure_isProb hp
  have hsg := subG_discreteMeasure_of_sum hp hmgf
  have h := @subG_expected_exp_sharp α ⊤ (discreteMeasure p) _ X Y τ
    (discreteMeasure_integrable hp X) (discreteMeasure_integrable hp (fun a => X a ^ 2))
    hτ0 hτ3 hsg
  rwa [integral_discreteMeasure hp, integral_discreteMeasure hp, integral_discreteMeasure hp] at h

theorem discrete_hoeffding {α : Type} [Fintype α] {p : α → ℝ} (hp : IsProb p)
    {X : α → ℝ} {a b : ℝ} (hbd : ∀ x, X x ∈ Set.Icc a b) (hmean : ∑ x, p x * X x = 0) :
    ∀ lam : ℝ, ∑ x, p x * Real.exp (lam * X x) ≤ Real.exp (lam ^ 2 * ((b - a) / 2) ^ 2 / 2) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasureTheory.IsProbabilityMeasure (discreteMeasure p) := discreteMeasure_isProb hp
  have hmeas : AEMeasurable X (discreteMeasure p) :=
    Measurable.aemeasurable (fun _ _ => trivial)
  have hint : ∫ x, X x ∂(discreteMeasure p) = 0 := by rw [integral_discreteMeasure hp, hmean]
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    hmeas (Filter.Eventually.of_forall hbd) hint
  intro lam
  have hm := hsg.mgf_le lam
  change (∫ x, Real.exp (lam * X x) ∂(discreteMeasure p)) ≤ _ at hm
  rw [integral_discreteMeasure hp] at hm
  refine hm.trans (le_of_eq ?_)
  congr 1
  push_cast
  rw [Real.norm_eq_abs, div_pow, sq_abs]
  ring

/-! ### Corollary 3.4 (Concentrated Privacy Loss) -/

def claim_8 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (D : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure D] (L : Ω → ℝ) (μ τ t : ℝ),
    0 < τ → MeasureTheory.Integrable L D → (∫ ω, L ω ∂D) ≤ μ →
    SubG (fun ω => L ω - ∫ ω', L ω' ∂D) D τ → 0 ≤ t →
    D.real {ω | μ + t * τ ≤ L ω} ≤ Real.exp (-(t ^ 2) / 2)

theorem prove_claim_8 : claim_8 := by
  intro Ω _ D _ L μ τ t hτ hL hmean hsub ht
  have hset : {ω | μ + t * τ ≤ L ω} ⊆ {ω | t * τ ≤ L ω - ∫ ω', L ω' ∂D} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  have hmono := MeasureTheory.measureReal_mono hset (MeasureTheory.measure_ne_top D _)
  refine hmono.trans ?_
  exact tail_up hτ hsub ht

/-! ### Theorem 3.5 (Gaussian is CDP) & Corollary 3.6 (Group CDP for Gaussian) -/

theorem llr_gaussianReal_ae (a b : ℝ) {v : NNReal} (hv : v ≠ 0) :
    MeasureTheory.llr (ProbabilityTheory.gaussianReal a v) (ProbabilityTheory.gaussianReal b v)
      =ᵐ[ProbabilityTheory.gaussianReal a v]
      fun x => ((a - b) / (v : ℝ)) * (x - a) + (a - b) ^ 2 / (2 * (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hga : ProbabilityTheory.gaussianReal a v =
      MeasureTheory.volume.withDensity (ProbabilityTheory.gaussianPDF a v) :=
    ProbabilityTheory.gaussianReal_of_var_ne_zero a hv
  have hgb : ProbabilityTheory.gaussianReal b v =
      MeasureTheory.volume.withDensity (ProbabilityTheory.gaussianPDF b v) :=
    ProbabilityTheory.gaussianReal_of_var_ne_zero b hv
  have hpdf_b_meas : AEMeasurable (ProbabilityTheory.gaussianPDF b v) MeasureTheory.volume :=
    (ProbabilityTheory.measurable_gaussianPDFReal b v).ennreal_ofReal.aemeasurable
  have hpdf_b_nz : ∀ᵐ x ∂MeasureTheory.volume, ProbabilityTheory.gaussianPDF b v x ≠ 0 := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [ProbabilityTheory.gaussianPDF_def]
    exact (ENNReal.ofReal_pos.mpr (ProbabilityTheory.gaussianPDFReal_pos b v x hv)).ne'
  have hpdf_b_nt : ∀ᵐ x ∂MeasureTheory.volume, ProbabilityTheory.gaussianPDF b v x ≠ ⊤ := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [ProbabilityTheory.gaussianPDF_def]
    exact ENNReal.ofReal_ne_top
  have hrn1 : (ProbabilityTheory.gaussianReal a v).rnDeriv (ProbabilityTheory.gaussianReal b v)
      =ᵐ[MeasureTheory.volume]
      fun x => (ProbabilityTheory.gaussianPDF b v x)⁻¹ *
        (ProbabilityTheory.gaussianReal a v).rnDeriv MeasureTheory.volume x := by
    rw [hgb]
    exact MeasureTheory.Measure.rnDeriv_withDensity_right
      (ProbabilityTheory.gaussianReal a v) MeasureTheory.volume hpdf_b_meas hpdf_b_nz hpdf_b_nt
  have hrn2 := ProbabilityTheory.rnDeriv_gaussianReal a v
  have hrn_vol : (ProbabilityTheory.gaussianReal a v).rnDeriv (ProbabilityTheory.gaussianReal b v)
      =ᵐ[MeasureTheory.volume]
      fun x => (ProbabilityTheory.gaussianPDF b v x)⁻¹ * ProbabilityTheory.gaussianPDF a v x := by
    filter_upwards [hrn1, hrn2] with x hx1 hx2
    rw [hx1, hx2]
  have hac : MeasureTheory.Measure.AbsolutelyContinuous
      (ProbabilityTheory.gaussianReal a v) MeasureTheory.volume := by
    rw [hga]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have hrn_ga := hac.ae_eq hrn_vol
  filter_upwards [hrn_ga] with x hx
  simp only [MeasureTheory.llr_def, hx]
  have hpa : 0 < ProbabilityTheory.gaussianPDFReal a v x :=
    ProbabilityTheory.gaussianPDFReal_pos a v x hv
  have hpb : 0 < ProbabilityTheory.gaussianPDFReal b v x :=
    ProbabilityTheory.gaussianPDFReal_pos b v x hv
  have htoReal : ((ProbabilityTheory.gaussianPDF b v x)⁻¹ *
      ProbabilityTheory.gaussianPDF a v x).toReal =
      ProbabilityTheory.gaussianPDFReal a v x / ProbabilityTheory.gaussianPDFReal b v x := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ProbabilityTheory.toReal_gaussianPDF,
      ProbabilityTheory.toReal_gaussianPDF, div_eq_inv_mul]
  rw [htoReal]
  simp only [ProbabilityTheory.gaussianPDFReal_def]
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hc_ne : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 := ne_of_gt hc_pos
  rw [mul_div_mul_left _ _ hc_ne, ← Real.exp_sub, Real.log_exp]
  have hv_ne : (v : ℝ) ≠ 0 := ne_of_gt hv_pos
  field_simp
  ring

theorem gaussian_dsubG (a b σ τ : ℝ) (hσ : 0 < σ) (hτ : |a - b| / σ ≤ τ) :
    DsubGm (ProbabilityTheory.gaussianReal a ⟨σ ^ 2, sq_nonneg σ⟩)
      (ProbabilityTheory.gaussianReal b ⟨σ ^ 2, sq_nonneg σ⟩) (τ ^ 2 / 2) τ := by
  set v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩ with hv_def
  have hv_ne : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := by rw [h]; rfl
    have : σ ^ 2 = 0 := this
    nlinarith
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hllr := llr_gaussianReal_ae a b hv_ne
  set c : ℝ := (a - b) / σ ^ 2 with hc_def
  set d : ℝ := (a - b) ^ 2 / (2 * σ ^ 2) with hd_def
  have hllr' : MeasureTheory.llr (ProbabilityTheory.gaussianReal a v)
      (ProbabilityTheory.gaussianReal b v) =ᵐ[ProbabilityTheory.gaussianReal a v]
      fun x => c * (x - a) + d := by
    simpa [hv_coe, hc_def, hd_def] using hllr
  have hint_id : MeasureTheory.Integrable (fun x : ℝ => x) (ProbabilityTheory.gaussianReal a v) := by
    have h := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := a) (v := v) (1 : ℝ)
    have h2 := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := a) (v := v) (-1 : ℝ)
    have hp := ProbabilityTheory.integrable_rpow_of_integrable_exp_mul (t := 1) (by norm_num)
      h (by simpa using h2) (p := 1) (by norm_num)
    simpa using hp
  have hint_aff : MeasureTheory.Integrable (fun x : ℝ => c * (x - a) + d)
      (ProbabilityTheory.gaussianReal a v) :=
    ((hint_id.sub (MeasureTheory.integrable_const a)).const_mul c).add
      (MeasureTheory.integrable_const d)
  have hint_llr : MeasureTheory.Integrable
      (MeasureTheory.llr (ProbabilityTheory.gaussianReal a v)
        (ProbabilityTheory.gaussianReal b v)) (ProbabilityTheory.gaussianReal a v) :=
    hint_aff.congr hllr'.symm
  have hmean_llr : ∫ x, MeasureTheory.llr (ProbabilityTheory.gaussianReal a v)
      (ProbabilityTheory.gaussianReal b v) x ∂(ProbabilityTheory.gaussianReal a v) = d := by
    rw [MeasureTheory.integral_congr_ae hllr']
    have hsub := MeasureTheory.integral_sub hint_id (MeasureTheory.integrable_const a)
    have hmul := MeasureTheory.integral_const_mul (μ := ProbabilityTheory.gaussianReal a v)
      c (fun x : ℝ => x - a)
    have hadd := MeasureTheory.integral_add
      ((hint_id.sub (MeasureTheory.integrable_const a)).const_mul c)
      (MeasureTheory.integrable_const d)
    have hid : ∫ x : ℝ, x ∂(ProbabilityTheory.gaussianReal a v) = a :=
      ProbabilityTheory.integral_id_gaussianReal
    have hca : ∫ _ : ℝ, a ∂(ProbabilityTheory.gaussianReal a v) = a := by simp
    have hcd : ∫ _ : ℝ, d ∂(ProbabilityTheory.gaussianReal a v) = d := by simp
    calc ∫ x, (c * (x - a) + d) ∂(ProbabilityTheory.gaussianReal a v)
        = (∫ x, c * (x - a) ∂(ProbabilityTheory.gaussianReal a v)) +
            ∫ _ : ℝ, d ∂(ProbabilityTheory.gaussianReal a v) := hadd
      _ = c * (∫ x, (x - a) ∂(ProbabilityTheory.gaussianReal a v)) + d := by rw [hmul, hcd]
      _ = c * (a - a) + d := by rw [hsub, hid, hca]
      _ = d := by ring
  have hmean_le : d ≤ τ ^ 2 / 2 := by
    have hnn : 0 ≤ |a - b| / σ := by positivity
    have hsq : (|a - b| / σ) ^ 2 ≤ τ ^ 2 := by nlinarith
    have heq : (|a - b| / σ) ^ 2 / 2 = d := by
      rw [div_pow, sq_abs, hd_def]; ring
    linarith
  have hcent : (fun x => MeasureTheory.llr (ProbabilityTheory.gaussianReal a v)
      (ProbabilityTheory.gaussianReal b v) x -
      ∫ x', MeasureTheory.llr (ProbabilityTheory.gaussianReal a v)
        (ProbabilityTheory.gaussianReal b v) x' ∂(ProbabilityTheory.gaussianReal a v))
      =ᵐ[ProbabilityTheory.gaussianReal a v]
      fun x => c * (x - a) := by
    rw [hmean_llr]
    filter_upwards [hllr'] with x hx
    rw [hx]; ring
  have hsg_aff : SubG (fun x => c * (x - a)) (ProbabilityTheory.gaussianReal a v) τ := by
    refine ProbabilityTheory.HasSubgaussianMGF.mk (fun t => ?_) (fun t => ?_)
    · have hexp := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := a) (v := v) (t * c)
      have hconst := hexp.const_mul (Real.exp (-(t * c * a)))
      refine hconst.congr (Filter.Eventually.of_forall (fun x => ?_))
      dsimp only
      rw [← Real.exp_add]
      congr 1; ring
    · have hmgf_eq : ProbabilityTheory.mgf (fun x => c * (x - a))
          (ProbabilityTheory.gaussianReal a v) t = Real.exp ((c ^ 2 * σ ^ 2) * t ^ 2 / 2) := by
        have h1 : (fun x : ℝ => c * (x - a)) = (fun x : ℝ => c * x + -(c * a)) := by
          ext x; ring
        rw [h1, ProbabilityTheory.mgf_add_const, ProbabilityTheory.mgf_const_mul]
        have h2 : ProbabilityTheory.mgf (fun x : ℝ => x) (ProbabilityTheory.gaussianReal a v) (c * t) =
            Real.exp (a * (c * t) + (v : ℝ) * (c * t) ^ 2 / 2) := by
          have := congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := a) (v := v)) (c * t)
          exact this
        rw [h2, ← Real.exp_add, hv_coe]
        congr 1; ring
      rw [hmgf_eq, subG_nnreal_coe]
      apply Real.exp_le_exp.mpr
      have hcs : c ^ 2 * σ ^ 2 = (|a - b| / σ) ^ 2 := by
        rw [hc_def, div_pow, div_pow, sq_abs]
        have hσ_ne : σ ≠ 0 := ne_of_gt hσ
        field_simp
      rw [hcs]
      have hnn : 0 ≤ |a - b| / σ := by positivity
      have hsq : (|a - b| / σ) ^ 2 ≤ τ ^ 2 := by nlinarith
      have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
      nlinarith
  refine ⟨hint_llr, ?_, hsg_aff.congr hcent.symm⟩
  rw [hmean_llr]
  exact hmean_le

theorem hammingDist_sensitivity_bound {U : Type} [DecidableEq U] {n : ℕ}
    (f : (Fin n → U) → ℝ) (Δf : ℝ) (hΔ : 0 ≤ Δf)
    (hsens : ∀ x y : Fin n → U, hammingDist x y = 1 → |f x - f y| ≤ Δf) :
    ∀ (s : ℕ) (x y : Fin n → U), hammingDist x y ≤ s → |f x - f y| ≤ (s : ℝ) * Δf := by
  intro s
  induction s with
  | zero =>
    intro x y h
    have h0 : hammingDist x y = 0 := Nat.eq_zero_of_le_zero h
    have hxy : x = y := hammingDist_eq_zero.mp h0
    subst hxy
    simp
  | succ s ih =>
    intro x y h
    by_cases hle : hammingDist x y ≤ s
    · have hrec := ih x y hle
      push_cast
      nlinarith
    · have heq : hammingDist x y = s + 1 := by omega
      have hne : (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have : hammingDist x y = 0 := by simp [hammingDist, hemp]
        omega
      obtain ⟨i0, hi0⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0
      let z : Fin n → U := Function.update x i0 (y i0)
      have hxz : hammingDist x z = 1 := by
        have hfilt : Finset.univ.filter (fun i : Fin n => x i ≠ z i) = {i0} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, z]
          by_cases hi : i = i0
          · subst hi; simp [hi0]
          · simp [hi]
        simp [hammingDist, hfilt]
      have hzy : hammingDist z y = s := by
        have hfilt : Finset.univ.filter (fun i : Fin n => z i ≠ y i) =
            (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).erase i0 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, z]
          by_cases hi : i = i0
          · subst hi; simp
          · simp [hi]
        have hmem : i0 ∈ Finset.univ.filter (fun i : Fin n => x i ≠ y i) := by
          simp [hi0]
        have hcard : hammingDist z y = hammingDist x y - 1 := by
          simp only [hammingDist, hfilt, Finset.card_erase_of_mem hmem]
        omega
      have h1 := hsens x z hxz
      have h2 := ih z y (le_of_eq hzy)
      have htri : |f x - f y| ≤ |f x - f z| + |f z - f y| := by
        have : f x - f y = (f x - f z) + (f z - f y) := by ring
        rw [this]
        exact abs_add_le _ _
      push_cast
      linarith

def claim_9 : Prop :=
  ∀ (U : Type) [DecidableEq U] (n : ℕ) (f : (Fin n → U) → ℝ) (Δf σ : ℝ),
    0 ≤ Δf → 0 < σ →
    (∀ x y : Fin n → U, hammingDist x y = 1 → |f x - f y| ≤ Δf) →
    ∀ x y : Fin n → U, hammingDist x y = 1 →
      DsubGm (ProbabilityTheory.gaussianReal (f x) ⟨σ ^ 2, sq_nonneg σ⟩)
        (ProbabilityTheory.gaussianReal (f y) ⟨σ ^ 2, sq_nonneg σ⟩)
        ((Δf / σ) ^ 2 / 2) (Δf / σ)

theorem prove_claim_9 : claim_9 := by
  intro U _ n f Δf σ _ hσ hsens x y hxy
  refine gaussian_dsubG (f x) (f y) σ (Δf / σ) hσ ?_
  exact div_le_div_of_nonneg_right (hsens x y hxy) (le_of_lt hσ)

def claim_10 : Prop :=
  ∀ (U : Type) [DecidableEq U] (n s : ℕ) (f : (Fin n → U) → ℝ) (Δf σ : ℝ),
    0 ≤ Δf → 0 < σ →
    (∀ x y : Fin n → U, hammingDist x y = 1 → |f x - f y| ≤ Δf) →
    ∀ x y : Fin n → U, hammingDist x y ≤ s →
      DsubGm (ProbabilityTheory.gaussianReal (f x) ⟨σ ^ 2, sq_nonneg σ⟩)
        (ProbabilityTheory.gaussianReal (f y) ⟨σ ^ 2, sq_nonneg σ⟩)
        (((s : ℝ) * Δf / σ) ^ 2 / 2) ((s : ℝ) * Δf)

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  let f : (Fin 1 → Bool) → ℝ := fun d => if d 0 then 1 else 0
  have hsens : ∀ x y : Fin 1 → Bool, hammingDist x y = 1 → |f x - f y| ≤ 1 := by
    intro x y _
    dsimp only [f]
    cases x 0 <;> cases y 0 <;> norm_num
  let x0 : Fin 1 → Bool := fun _ => true
  let y0 : Fin 1 → Bool := fun _ => false
  have hdist : hammingDist x0 y0 ≤ 1 := by
    have : hammingDist x0 y0 = 1 := by decide
    omega
  have hc := h Bool 1 1 f 1 (1 / 2) (by norm_num) (by norm_num) hsens x0 y0 hdist
  have hsg := hc.2.2
  have hfx : f x0 = 1 := rfl
  have hfy : f y0 = 0 := rfl
  rw [hfx, hfy] at hsg
  set v : NNReal := ⟨(1 / 2 : ℝ) ^ 2, sq_nonneg _⟩ with hv_def
  have hv_coe : (v : ℝ) = 1 / 4 := by
    change ((1 / 2 : ℝ) ^ 2) = 1 / 4
    norm_num
  have hv_ne : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := by rw [h0]; rfl
    linarith
  have hllr := llr_gaussianReal_ae 1 0 hv_ne
  have hllr' : MeasureTheory.llr (ProbabilityTheory.gaussianReal 1 v)
      (ProbabilityTheory.gaussianReal 0 v) =ᵐ[ProbabilityTheory.gaussianReal 1 v]
      fun z => 4 * (z - 1) + 2 := by
    filter_upwards [hllr] with z hz
    rw [hz, hv_coe]; ring
  have hint_id : MeasureTheory.Integrable (fun z : ℝ => z) (ProbabilityTheory.gaussianReal 1 v) := by
    have h1 := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 1) (v := v) (1 : ℝ)
    have h2 := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 1) (v := v) (-1 : ℝ)
    simpa using ProbabilityTheory.integrable_rpow_of_integrable_exp_mul (t := 1) (by norm_num)
      h1 (by simpa using h2) (p := 1) (by norm_num)
  have hmean : ∫ z, MeasureTheory.llr (ProbabilityTheory.gaussianReal 1 v)
      (ProbabilityTheory.gaussianReal 0 v) z ∂(ProbabilityTheory.gaussianReal 1 v) = 2 := by
    rw [MeasureTheory.integral_congr_ae hllr']
    have hsub := MeasureTheory.integral_sub hint_id (MeasureTheory.integrable_const (1 : ℝ))
    have hmul := MeasureTheory.integral_const_mul (μ := ProbabilityTheory.gaussianReal 1 v)
      (4 : ℝ) (fun z : ℝ => z - 1)
    have hadd := MeasureTheory.integral_add
      ((hint_id.sub (MeasureTheory.integrable_const (1 : ℝ))).const_mul (4 : ℝ))
      (MeasureTheory.integrable_const (2 : ℝ))
    have hid : ∫ z : ℝ, z ∂(ProbabilityTheory.gaussianReal 1 v) = 1 :=
      ProbabilityTheory.integral_id_gaussianReal
    have hc1 : ∫ _ : ℝ, (1 : ℝ) ∂(ProbabilityTheory.gaussianReal 1 v) = 1 := by simp
    have hc2 : ∫ _ : ℝ, (2 : ℝ) ∂(ProbabilityTheory.gaussianReal 1 v) = 2 := by simp
    calc ∫ z, (4 * (z - 1) + 2) ∂(ProbabilityTheory.gaussianReal 1 v)
        = (∫ z, 4 * (z - 1) ∂(ProbabilityTheory.gaussianReal 1 v)) +
            ∫ _ : ℝ, (2 : ℝ) ∂(ProbabilityTheory.gaussianReal 1 v) := hadd
      _ = 4 * (∫ z, (z - 1) ∂(ProbabilityTheory.gaussianReal 1 v)) + 2 := by rw [hmul, hc2]
      _ = 4 * (1 - 1) + 2 := by rw [hsub, hid, hc1]
      _ = 2 := by ring
  have hcent : (fun z => MeasureTheory.llr (ProbabilityTheory.gaussianReal 1 v)
      (ProbabilityTheory.gaussianReal 0 v) z -
      ∫ z', MeasureTheory.llr (ProbabilityTheory.gaussianReal 1 v)
        (ProbabilityTheory.gaussianReal 0 v) z' ∂(ProbabilityTheory.gaussianReal 1 v))
      =ᵐ[ProbabilityTheory.gaussianReal 1 v]
      fun z => 4 * (z - 1) := by
    rw [hmean]
    filter_upwards [hllr'] with z hz
    rw [hz]; ring
  have hsg4 : SubG (fun z => 4 * (z - 1)) (ProbabilityTheory.gaussianReal 1 v) ((1 : ℕ) * 1) :=
    hsg.congr hcent
  have hm := hsg4.mgf_le 1
  have hmgf_val : ProbabilityTheory.mgf (fun z => 4 * (z - 1))
      (ProbabilityTheory.gaussianReal 1 v) 1 = Real.exp 2 := by
    have h1 : (fun z : ℝ => 4 * (z - 1)) = (fun z : ℝ => 4 * z + (-4)) := by ext z; ring
    rw [h1, ProbabilityTheory.mgf_add_const, ProbabilityTheory.mgf_const_mul]
    have h2 : ProbabilityTheory.mgf (fun z : ℝ => z) (ProbabilityTheory.gaussianReal 1 v) (4 * 1) =
        Real.exp (1 * (4 * 1) + (v : ℝ) * (4 * 1) ^ 2 / 2) :=
      congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := 1) (v := v)) (4 * 1)
    rw [h2, ← Real.exp_add, hv_coe]
    congr 1; norm_num
  rw [hmgf_val, subG_nnreal_coe] at hm
  have hle := Real.exp_le_exp.mp hm
  norm_num at hle

def claim_11 : Prop :=
  ∀ (U : Type) [DecidableEq U] (n s : ℕ) (f : (Fin n → U) → ℝ) (Δf σ : ℝ),
    0 ≤ Δf → 0 < σ →
    (∀ x y : Fin n → U, hammingDist x y = 1 → |f x - f y| ≤ Δf) →
    ∀ x y : Fin n → U, hammingDist x y ≤ s →
      DsubGm (ProbabilityTheory.gaussianReal (f x) ⟨σ ^ 2, sq_nonneg σ⟩)
        (ProbabilityTheory.gaussianReal (f y) ⟨σ ^ 2, sq_nonneg σ⟩)
        (((s : ℝ) * Δf / σ) ^ 2 / 2) ((s : ℝ) * Δf / σ)


theorem prove_claim_11 : claim_11 := by
  intro U _ n s f Δf σ hΔ hσ hsens x y hxy
  refine gaussian_dsubG (f x) (f y) σ ((s : ℝ) * Δf / σ) hσ ?_
  exact div_le_div_of_nonneg_right (hammingDist_sensitivity_bound f Δf hΔ hsens s x y hxy)
    (le_of_lt hσ)

/-! ### Lemma 3.9 (Hoeffding's Lemma) -/

def claim_15 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (X : Ω → ℝ) (a b : ℝ),
    AEMeasurable X μ → (∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) → (∫ ω, X ω ∂μ = 0) →
    SubG X μ ((b - a) / 2)

theorem prove_claim_15 : claim_15 := by
  intro Ω _ μ _ X a b hmeas hmem hint
  have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (a := a) (b := b) hmeas hmem hint
  have hc : ((‖(b - a) / 2‖₊ ^ 2) : NNReal) = (‖b - a‖₊ / 2) ^ 2 := by
    simp
  show ProbabilityTheory.HasSubgaussianMGF X (‖(b - a) / 2‖₊ ^ 2) μ
  rw [hc]
  exact h

/-! ### Lemma 3.10 (Dwork-Rothblum-Vadhan) -/

theorem kld_nonneg {α : Type} [Fintype α] {p q : α → ℝ}
    (hp : IsProb p) (hq : IsProb q) (hp_pos : ∀ a, 0 < p a) (hq_pos : ∀ a, 0 < q a) :
    0 ≤ KLd p q := by
  have hterm : ∀ a : α, p a - q a ≤ p a * Real.log (p a / q a) := by
    intro a
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos a) (hp_pos a))
    have hinv : Real.log (q a / p a) = -Real.log (p a / q a) := by
      rw [Real.log_div (ne_of_gt (hq_pos a)) (ne_of_gt (hp_pos a)),
        Real.log_div (ne_of_gt (hp_pos a)) (ne_of_gt (hq_pos a))]
      ring
    rw [hinv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hp_pos a))
    have hsimp : p a * (q a / p a - 1) = q a - p a := by
      have hpne : p a ≠ 0 := ne_of_gt (hp_pos a)
      field_simp
    rw [hsimp] at hmul
    linarith
  have hsum : ∑ a : α, (p a - q a) ≤ ∑ a : α, p a * Real.log (p a / q a) :=
    Finset.sum_le_sum (fun a _ => hterm a)
  rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self] at hsum
  exact hsum

def claim_16 : Prop :=
  ∀ (α : Type) [Fintype α] (p q : α → ℝ) (ε : ℝ),
    0 ≤ ε → IsProb p → IsProb q → (∀ a, 0 < q a) → (∀ a, 0 < p a) →
    MaxDivd p q ε → MaxDivd q p ε →
    KLd p q ≤ KLd p q + KLd q p ∧ KLd p q + KLd q p ≤ ε * (Real.exp ε - 1)

theorem prove_claim_16 : claim_16 := by
  intro α _ p q ε hε hp hq hq_pos hp_pos hpq hqp
  constructor
  · linarith [kld_nonneg hq hp hq_pos hp_pos]
  · have hkl_sum : KLd p q + KLd q p = ∑ a : α, (p a - q a) * Real.log (p a / q a) := by
      unfold KLd
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hinv : Real.log (q a / p a) = -Real.log (p a / q a) := by
        rw [Real.log_div (ne_of_gt (hq_pos a)) (ne_of_gt (hp_pos a)),
          Real.log_div (ne_of_gt (hp_pos a)) (ne_of_gt (hq_pos a))]
        ring
      rw [hinv]; ring
    rw [hkl_sum]
    have habs_log : ∀ a : α, |Real.log (p a / q a)| ≤ ε := by
      intro a
      rw [abs_le]
      constructor
      · have h1 : Real.exp (-ε) ≤ p a / q a := by
          rw [Real.exp_neg, le_div_iff₀ (hq_pos a)]
          have h2 := hqp a
          have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
          have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hexp_pos))
          rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hexp_pos), one_mul] at this
        calc -ε = Real.log (Real.exp (-ε)) := (Real.log_exp (-ε)).symm
          _ ≤ Real.log (p a / q a) := Real.log_le_log (Real.exp_pos _) h1
      · have h1 : p a / q a ≤ Real.exp ε := (div_le_iff₀ (hq_pos a)).mpr (hpq a)
        calc Real.log (p a / q a) ≤ Real.log (Real.exp ε) :=
              Real.log_le_log (div_pos (hp_pos a) (hq_pos a)) h1
          _ = ε := Real.log_exp ε
    have hterm_le : ∀ a : α, (p a - q a) * Real.log (p a / q a) ≤ ε * |p a - q a| := by
      intro a
      have h1 : (p a - q a) * Real.log (p a / q a) ≤ |p a - q a| * |Real.log (p a / q a)| := by
        calc (p a - q a) * Real.log (p a / q a)
            ≤ |(p a - q a) * Real.log (p a / q a)| := le_abs_self _
          _ = |p a - q a| * |Real.log (p a / q a)| := abs_mul _ _
      have h2 := mul_le_mul_of_nonneg_left (habs_log a) (abs_nonneg (p a - q a))
      linarith
    have hsum1 : ∑ a : α, (p a - q a) * Real.log (p a / q a) ≤ ε * ∑ a : α, |p a - q a| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun a _ => hterm_le a)
    classical
    let S : Finset α := Finset.univ.filter (fun a => q a ≤ p a)
    let T : Finset α := Finset.univ.filter (fun a => ¬ q a ≤ p a)
    have hdisj : Disjoint S T := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : S ∪ T = Finset.univ := Finset.filter_union_filter_not_eq _ _
    have hsplit : ∀ f : α → ℝ, ∑ a : α, f a = (∑ a ∈ S, f a) + ∑ a ∈ T, f a := by
      intro f
      rw [← Finset.sum_union hdisj, hunion]
    set Δ : ℝ := ∑ a ∈ S, (p a - q a) with hΔ_def
    have hΔ_eq : ∑ a ∈ T, (q a - p a) = Δ := by
      have h0 : ∑ a : α, (p a - q a) = 0 := by
        rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
      rw [hsplit (fun a => p a - q a)] at h0
      have hneg : ∑ a ∈ T, (p a - q a) = -∑ a ∈ T, (q a - p a) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun a _ => by ring)
      linarith
    have habs_sum : ∑ a : α, |p a - q a| = 2 * Δ := by
      rw [hsplit (fun a => |p a - q a|)]
      have hS : ∑ a ∈ S, |p a - q a| = Δ := by
        rw [hΔ_def]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact abs_of_nonneg (by linarith)
      have hT : ∑ a ∈ T, |p a - q a| = Δ := by
        rw [← hΔ_eq]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha
        rw [abs_of_neg (by linarith)]; ring
      linarith
    have hS_bound : Δ ≤ (Real.exp ε - 1) * ∑ a ∈ S, q a := by
      rw [hΔ_def, Finset.mul_sum]
      refine Finset.sum_le_sum (fun a _ => ?_)
      linarith [hpq a]
    have hT_bound : Real.exp ε * Δ ≤ (Real.exp ε - 1) * ∑ a ∈ T, q a := by
      rw [← hΔ_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun a _ => ?_)
      have h1 := hqp a
      have h2 : Real.exp ε * (q a - p a) ≤ (Real.exp ε - 1) * q a := by linarith
      exact h2
    have hq_sum : (∑ a ∈ S, q a) + ∑ a ∈ T, q a = 1 := by
      rw [← hsplit q, hq.2]
    have hΔ_bound : (1 + Real.exp ε) * Δ ≤ Real.exp ε - 1 := by
      have hadd := add_le_add hS_bound hT_bound
      rw [← mul_add, hq_sum, mul_one] at hadd
      linarith
    have hΔ_nn : 0 ≤ Δ := by
      rw [hΔ_def]
      refine Finset.sum_nonneg (fun a ha => ?_)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      linarith
    have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
    have h2Δ : 2 * Δ ≤ Real.exp ε - 1 := by nlinarith
    rw [habs_sum] at hsum1
    exact hsum1.trans (mul_le_mul_of_nonneg_left h2Δ hε)

/-! ### Claim 3.16 (Case I of Proposition 3.15) -/

def claim_21 : Prop :=
  ∀ (ε α : ℝ), 0 ≤ ε → α ∈ Set.Icc 0 1 →
    α * (-1 + Real.exp (-ε)) ≥ Real.exp (-(α * ε)) - 1

theorem prove_claim_21 : claim_21 := by
  intro ε α _ hα
  obtain ⟨hα0, hα1⟩ := hα
  have hs : (-1 : ℝ) ≤ Real.exp (-ε) - 1 := by linarith [Real.exp_pos (-ε)]
  have hbern := rpow_one_add_le_one_add_mul_self (s := Real.exp (-ε) - 1) hs hα0 hα1
  rw [show (1 : ℝ) + (Real.exp (-ε) - 1) = Real.exp (-ε) by ring, ← Real.exp_mul] at hbern
  have harg : -ε * α = -(α * ε) := by ring
  rw [harg] at hbern
  linarith

/-! ### Claim 3.17 (Case II of Proposition 3.15) -/

def claim_22 : Prop :=
  ∀ (ε α : ℝ), 0 ≤ ε → α ∈ Set.Ico (-1) 0 →
    α * (-1 + Real.exp ε) ≤ 1 - Real.exp (-(α * ε))

theorem prove_claim_22 : claim_22 := by
  intro ε α _ hα
  obtain ⟨hα0, hα1⟩ := hα
  have hs : (-1 : ℝ) ≤ Real.exp ε - 1 := by linarith [Real.exp_pos ε]
  have hbern := rpow_one_add_le_one_add_mul_self (s := Real.exp ε - 1) hs
    (by linarith : (0 : ℝ) ≤ -α) (by linarith : -α ≤ 1)
  rw [show (1 : ℝ) + (Real.exp ε - 1) = Real.exp ε by ring, ← Real.exp_mul] at hbern
  have harg : ε * -α = -(α * ε) := by ring
  rw [harg] at hbern
  linarith

/-! ### Proposition 3.15 (KL Grows Under Split) -/

def claim_20 : Prop :=
  ∀ (α : Type) [Fintype α] [Nonempty α] (D D' : α → ℝ),
    IsProb D → IsProb D' → (∀ x, 0 < D x ∧ 0 < D' x) → 0 < SymMaxDiv D D' →
    ∀ x : α,
      splitM D D' (SymMaxDiv D D') x *
          Real.log (splitM D D' (SymMaxDiv D D') x / splitM' D D' (SymMaxDiv D D') x) -
        D x * Real.log (D x / D' x) ≥ 0

theorem split_kl_alg_neg {D' ε a : ℝ} (hden : Real.exp (-ε) - 1 ≠ 0) :
    Real.exp (-ε) * ((Real.exp (a * ε) * D' - D') / (Real.exp (-ε) - 1)) * (-ε) -
      Real.exp (a * ε) * D' * (a * ε) =
    (D' * ε * Real.exp (-ε) / (Real.exp (-ε) - 1)) *
      (Real.exp (a * ε) * (-1 + a * (-1 + Real.exp ε)) + 1) := by
  have hme : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
  rw [div_mul_eq_mul_div, ← sub_eq_zero]
  have hmul : (Real.exp (-ε) * ((Real.exp (a * ε) * D' - D') / (Real.exp (-ε) - 1)) * (-ε) -
      Real.exp (a * ε) * D' * (a * ε) -
      D' * ε * Real.exp (-ε) * (Real.exp (a * ε) * (-1 + a * (-1 + Real.exp ε)) + 1) /
        (Real.exp (-ε) - 1)) * (Real.exp (-ε) - 1) = 0 := by
    have h1 : Real.exp (-ε) * ((Real.exp (a * ε) * D' - D') / (Real.exp (-ε) - 1)) * (-ε) *
        (Real.exp (-ε) - 1) = Real.exp (-ε) * (Real.exp (a * ε) * D' - D') * (-ε) := by
      have : (Real.exp (a * ε) * D' - D') / (Real.exp (-ε) - 1) * (Real.exp (-ε) - 1) =
          Real.exp (a * ε) * D' - D' := div_mul_cancel₀ _ hden
      calc Real.exp (-ε) * ((Real.exp (a * ε) * D' - D') / (Real.exp (-ε) - 1)) * (-ε) *
            (Real.exp (-ε) - 1)
          = Real.exp (-ε) * (-ε) * ((Real.exp (a * ε) * D' - D') / (Real.exp (-ε) - 1) *
              (Real.exp (-ε) - 1)) := by ring
        _ = Real.exp (-ε) * (-ε) * (Real.exp (a * ε) * D' - D') := by rw [this]
        _ = Real.exp (-ε) * (Real.exp (a * ε) * D' - D') * (-ε) := by ring
    have h2 : D' * ε * Real.exp (-ε) * (Real.exp (a * ε) * (-1 + a * (-1 + Real.exp ε)) + 1) /
        (Real.exp (-ε) - 1) * (Real.exp (-ε) - 1) =
        D' * ε * Real.exp (-ε) * (Real.exp (a * ε) * (-1 + a * (-1 + Real.exp ε)) + 1) :=
      div_mul_cancel₀ _ hden
    rw [sub_mul, sub_mul, h1, h2]
    calc Real.exp (-ε) * (Real.exp (a * ε) * D' - D') * (-ε) -
          Real.exp (a * ε) * D' * (a * ε) * (Real.exp (-ε) - 1) -
          D' * ε * Real.exp (-ε) * (Real.exp (a * ε) * (-1 + a * (-1 + Real.exp ε)) + 1)
        = D' * ε * Real.exp (a * ε) * a * (1 - Real.exp (-ε) * Real.exp ε) := by ring
      _ = D' * ε * Real.exp (a * ε) * a * (1 - 1) := by rw [hme]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul).resolve_right hden

theorem split_kl_alg_pos {D' ε a : ℝ} (hden : Real.exp ε - 1 ≠ 0) :
    Real.exp ε * ((Real.exp (a * ε) * D' - D') / (Real.exp ε - 1)) * ε -
      Real.exp (a * ε) * D' * (a * ε) =
    (D' * ε * Real.exp ε / (Real.exp ε - 1)) *
      (Real.exp (a * ε) * (1 + a * (-1 + Real.exp (-ε))) - 1) := by
  have hme : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  rw [div_mul_eq_mul_div, ← sub_eq_zero]
  have hmul : (Real.exp ε * ((Real.exp (a * ε) * D' - D') / (Real.exp ε - 1)) * ε -
      Real.exp (a * ε) * D' * (a * ε) -
      D' * ε * Real.exp ε * (Real.exp (a * ε) * (1 + a * (-1 + Real.exp (-ε))) - 1) /
        (Real.exp ε - 1)) * (Real.exp ε - 1) = 0 := by
    have h1 : Real.exp ε * ((Real.exp (a * ε) * D' - D') / (Real.exp ε - 1)) * ε *
        (Real.exp ε - 1) = Real.exp ε * (Real.exp (a * ε) * D' - D') * ε := by
      have : (Real.exp (a * ε) * D' - D') / (Real.exp ε - 1) * (Real.exp ε - 1) =
          Real.exp (a * ε) * D' - D' := div_mul_cancel₀ _ hden
      calc Real.exp ε * ((Real.exp (a * ε) * D' - D') / (Real.exp ε - 1)) * ε *
            (Real.exp ε - 1)
          = Real.exp ε * ε * ((Real.exp (a * ε) * D' - D') / (Real.exp ε - 1) *
              (Real.exp ε - 1)) := by ring
        _ = Real.exp ε * ε * (Real.exp (a * ε) * D' - D') := by rw [this]
        _ = Real.exp ε * (Real.exp (a * ε) * D' - D') * ε := by ring
    have h2 : D' * ε * Real.exp ε * (Real.exp (a * ε) * (1 + a * (-1 + Real.exp (-ε))) - 1) /
        (Real.exp ε - 1) * (Real.exp ε - 1) =
        D' * ε * Real.exp ε * (Real.exp (a * ε) * (1 + a * (-1 + Real.exp (-ε))) - 1) :=
      div_mul_cancel₀ _ hden
    rw [sub_mul, sub_mul, h1, h2]
    calc Real.exp ε * (Real.exp (a * ε) * D' - D') * ε -
          Real.exp (a * ε) * D' * (a * ε) * (Real.exp ε - 1) -
          D' * ε * Real.exp ε * (Real.exp (a * ε) * (1 + a * (-1 + Real.exp (-ε))) - 1)
        = D' * ε * Real.exp (a * ε) * a * (1 - Real.exp ε * Real.exp (-ε)) := by ring
      _ = D' * ε * Real.exp (a * ε) * a * (1 - 1) := by rw [hme]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul).resolve_right hden

theorem split_kl_pointwise {D D' ε : ℝ} (hD : 0 < D) (hD' : 0 < D') (hε : 0 < ε)
    (hbd : |Real.log (D / D')| ≤ ε) :
    let σ : ℝ := if D' ≤ D then 1 else -1
    let m' : ℝ := (D - D') / (Real.exp (σ * ε) - 1)
    let m : ℝ := Real.exp (σ * ε) * m'
    m * Real.log (m / m') - D * Real.log (D / D') ≥ 0 := by
  intro σ m' m
  set a : ℝ := Real.log (D / D') / ε with ha_def
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  have hD_eq : D = Real.exp (a * ε) * D' := by
    have h1 : a * ε = Real.log (D / D') := by rw [ha_def]; field_simp
    rw [h1, Real.exp_log (div_pos hD hD'), div_mul_cancel₀ _ (ne_of_gt hD')]
  have ha_abs : |a| ≤ 1 := by
    rw [ha_def, abs_div, abs_of_pos hε, div_le_one hε]
    exact hbd
  by_cases hEq : D = D'
  · subst hEq
    have hm'0 : m' = 0 := by simp [m']
    have hm0 : m = 0 := by simp [m, hm'0]
    simp [hm0, div_self (ne_of_gt hD)]
  · have hm'_pos : 0 < m' := by
      dsimp only [m', σ]
      split_ifs with hle
      · have hlt : D' < D := lt_of_le_of_ne hle (Ne.symm hEq)
        have hden : 0 < Real.exp (1 * ε) - 1 := by
          rw [one_mul]; linarith [Real.one_lt_exp_iff.mpr hε]
        exact div_pos (by linarith) hden
      · have hlt : D < D' := lt_of_not_ge hle
        have hden : Real.exp (-1 * ε) - 1 < 0 := by
          have : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          rw [show (-1 : ℝ) * ε = -ε by ring]; linarith
        exact div_pos_of_neg_of_neg (by linarith) hden
    have hlog_m : Real.log (m / m') = σ * ε := by
      dsimp only [m]
      rw [mul_div_cancel_right₀ _ (ne_of_gt hm'_pos), Real.log_exp]
    rw [hlog_m]
    have hlog_D : Real.log (D / D') = a * ε := by rw [ha_def]; field_simp
    rw [hlog_D]
    dsimp only [m, m']
    rcases lt_or_gt_of_ne hEq with hlt | hgt
    · have hσ : σ = -1 := by simp [σ, not_le.mpr hlt]
      have ha_neg : a < 0 := by
        rw [ha_def]
        exact div_neg_of_neg_of_pos (Real.log_neg (div_pos hD hD') ((div_lt_one hD').mpr hlt)) hε
      have ha_mem : a ∈ Set.Ico (-1) 0 := ⟨(abs_le.mp ha_abs).1, ha_neg⟩
      have hc2 := prove_claim_22 ε a (le_of_lt hε) ha_mem
      have hden_neg : Real.exp (-ε) - 1 < 0 := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -ε < 0)]
      have hfac_nonpos : D' * ε * Real.exp (-ε) / (Real.exp (-ε) - 1) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_lt hden_neg)
      have hexp_mul : Real.exp (a * ε) * Real.exp (-(a * ε)) = 1 := by
        rw [← Real.exp_add]; simp
      have hinner_nonpos : Real.exp (a * ε) * (-1 + a * (-1 + Real.exp ε)) + 1 ≤ 0 := by
        have h1 : Real.exp (a * ε) * (-1 + a * (-1 + Real.exp ε)) ≤
            Real.exp (a * ε) * (-1 + (1 - Real.exp (-(a * ε)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
        linarith
      rw [hσ, hD_eq, show (-1 : ℝ) * ε = -ε by ring]
      rw [split_kl_alg_neg (ne_of_lt hden_neg)]
      exact mul_nonneg_of_nonpos_of_nonpos hfac_nonpos hinner_nonpos
    · have hσ : σ = 1 := by simp [σ, le_of_lt hgt]
      have ha_pos : 0 ≤ a := by
        rw [ha_def]
        exact div_nonneg (Real.log_nonneg ((one_le_div hD').mpr (le_of_lt hgt))) (le_of_lt hε)
      have ha_mem : a ∈ Set.Icc 0 1 := ⟨ha_pos, (abs_le.mp ha_abs).2⟩
      have hc1 := prove_claim_21 ε a (le_of_lt hε) ha_mem
      have hden_pos : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
      have hfac_nonneg : 0 ≤ D' * ε * Real.exp ε / (Real.exp ε - 1) := by positivity
      have hexp_mul : Real.exp (a * ε) * Real.exp (-(a * ε)) = 1 := by
        rw [← Real.exp_add]; simp
      have hinner_nonneg : 0 ≤ Real.exp (a * ε) * (1 + a * (-1 + Real.exp (-ε))) - 1 := by
        have h1 : Real.exp (a * ε) * (1 + (Real.exp (-(a * ε)) - 1)) ≤
            Real.exp (a * ε) * (1 + a * (-1 + Real.exp (-ε))) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
        linarith
      rw [hσ, hD_eq, one_mul]
      rw [split_kl_alg_pos (ne_of_gt hden_pos)]
      exact mul_nonneg hfac_nonneg hinner_nonneg

theorem prove_claim_20 : claim_20 := by
  intro α _ _ D D' _ _ hpos hε x
  have hbd : |Real.log (D x / D' x)| ≤ SymMaxDiv D D' :=
    Finset.le_sup' (f := fun a => |Real.log (D a / D' a)|) (Finset.mem_univ x)
  exact split_kl_pointwise (hpos x).1 (hpos x).2 hε hbd

/-! ### Lemma 3.13 (Max-Divergent / Antipodal Reduction) -/

def claim_18 : Prop :=
  ∀ (α : Type) [Fintype α] [Nonempty α] (p q : α → ℝ),
    IsProb p → IsProb q → (∀ a, 0 < p a ∧ 0 < q a) →
    ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (M M' : β → ℝ),
      IsProb M ∧ IsProb M' ∧ (∀ b, 0 < M b ∧ 0 < M' b) ∧
      IsAntipodal M M' ∧ SymMaxDiv M M' = SymMaxDiv p q ∧ KLd p q ≤ KLd M M'

theorem prove_claim_18 : claim_18 := by
  intro α _ hne p q hp hq hpos
  set ε : ℝ := SymMaxDiv p q with hε_def
  have hε_nn : 0 ≤ ε := by
    obtain ⟨a0⟩ := hne
    exact (abs_nonneg _).trans
      (Finset.le_sup' (f := fun a => |Real.log (p a / q a)|) (Finset.mem_univ a0))
  by_cases hε0 : ε = 0
  · refine ⟨α, inferInstance, hne, p, q, hp, hq, hpos, ?_, rfl, le_rfl⟩
    refine ⟨1, by norm_num, by rw [← hε_def, hε0]; norm_num, fun a => ?_⟩
    have hle : |Real.log (p a / q a)| ≤ 0 := by
      rw [← hε0, hε_def]
      exact Finset.le_sup' (f := fun b => |Real.log (p b / q b)|) (Finset.mem_univ a)
    have h0 : Real.log (p a / q a) = 0 := abs_nonpos_iff.mp hle
    right; left; exact h0
  · have hε_pos : 0 < ε := lt_of_le_of_ne hε_nn (Ne.symm hε0)
    let M0 : α × Bool → ℝ := fun z =>
      if z.2 then splitM p q ε z.1 else p z.1 - splitM p q ε z.1
    let M0' : α × Bool → ℝ := fun z =>
      if z.2 then splitM' p q ε z.1 else q z.1 - splitM' p q ε z.1
    have hbd_all : ∀ a : α, |Real.log (p a / q a)| ≤ ε := fun a =>
      Finset.le_sup' (f := fun b => |Real.log (p b / q b)|) (Finset.mem_univ a)
    have hsplit_props : ∀ a : α,
        0 ≤ splitM' p q ε a ∧ splitM' p q ε a ≤ q a ∧
        0 ≤ splitM p q ε a ∧ splitM p q ε a ≤ p a ∧
        p a - splitM p q ε a = q a - splitM' p q ε a := by
      intro a
      have hp_pos := (hpos a).1
      have hq_pos := (hpos a).2
      have hle_pq : p a ≤ Real.exp ε * q a := by
        have h1 : Real.log (p a / q a) ≤ ε := (abs_le.mp (hbd_all a)).2
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (div_pos hp_pos hq_pos), div_le_iff₀ hq_pos] at h2
        exact h2
      have hle_qp : q a ≤ Real.exp ε * p a := by
        have h1 : -ε ≤ Real.log (p a / q a) := (abs_le.mp (hbd_all a)).1
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (div_pos hp_pos hq_pos), Real.exp_neg, le_div_iff₀ hq_pos] at h2
        have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
        have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hexp_pos)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hexp_pos), one_mul] at h3
      have hsame : p a - splitM p q ε a = q a - splitM' p q ε a := by
        unfold splitM splitM'
        have hden_ne : Real.exp (splitSign p q a * ε) - 1 ≠ 0 := by
          unfold splitSign
          split_ifs
          · rw [one_mul]; linarith [Real.one_lt_exp_iff.mpr hε_pos]
          · rw [show (-1 : ℝ) * ε = -ε by ring]
            linarith [Real.exp_lt_one_iff.mpr (by linarith : -ε < 0)]
        field_simp
        ring
      by_cases hle : q a ≤ p a
      · have hσ : splitSign p q a = 1 := by simp [splitSign, hle]
        have hden : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε_pos]
        have hm'_nn : 0 ≤ splitM' p q ε a := by
          unfold splitM'; rw [hσ, one_mul]; exact div_nonneg (by linarith) (le_of_lt hden)
        have hm'_le : splitM' p q ε a ≤ q a := by
          unfold splitM'; rw [hσ, one_mul, div_le_iff₀ hden]; linarith
        have hm_nn : 0 ≤ splitM p q ε a := by
          unfold splitM; exact mul_nonneg (Real.exp_nonneg _) hm'_nn
        have hm_le : splitM p q ε a ≤ p a := by linarith
        exact ⟨hm'_nn, hm'_le, hm_nn, hm_le, hsame⟩
      · have hσ : splitSign p q a = -1 := by simp [splitSign, hle]
        have hlt : p a < q a := lt_of_not_ge hle
        have hden : Real.exp (-ε) - 1 < 0 := by
          linarith [Real.exp_lt_one_iff.mpr (by linarith : -ε < 0)]
        have hm'_nn : 0 ≤ splitM' p q ε a := by
          unfold splitM'; rw [hσ, show (-1 : ℝ) * ε = -ε by ring]
          exact div_nonneg_of_nonpos (by linarith) (le_of_lt hden)
        have hm'_le : splitM' p q ε a ≤ q a := by
          unfold splitM'; rw [hσ, show (-1 : ℝ) * ε = -ε by ring, div_le_iff_of_neg hden]
          have h1 : Real.exp (-ε) * q a ≤ p a := by
            rw [Real.exp_neg]
            have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
            have := mul_le_mul_of_nonneg_left hle_qp (inv_nonneg.mpr (le_of_lt hexp_pos))
            rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hexp_pos), one_mul] at this
          linarith
        have hm_nn : 0 ≤ splitM p q ε a := by
          unfold splitM; exact mul_nonneg (Real.exp_nonneg _) hm'_nn
        have hm_le : splitM p q ε a ≤ p a := by linarith
        exact ⟨hm'_nn, hm'_le, hm_nn, hm_le, hsame⟩
    have hM0_nn : ∀ z : α × Bool, 0 ≤ M0 z := by
      intro ⟨a, b⟩; cases b <;> simp only [M0, Bool.false_eq_true, ↓reduceIte]
      · linarith [(hsplit_props a).2.2.2.1]
      · exact (hsplit_props a).2.2.1
    have hM0'_nn : ∀ z : α × Bool, 0 ≤ M0' z := by
      intro ⟨a, b⟩; cases b <;> simp only [M0', Bool.false_eq_true, ↓reduceIte]
      · linarith [(hsplit_props a).2.1]
      · exact (hsplit_props a).1
    have hpos_iff : ∀ z : α × Bool, 0 < M0 z ↔ 0 < M0' z := by
      intro ⟨a, b⟩; cases b <;> simp only [M0, M0', Bool.false_eq_true, ↓reduceIte]
      · rw [(hsplit_props a).2.2.2.2]
      · unfold splitM
        constructor <;> intro h
        · exact pos_of_mul_pos_right h (Real.exp_nonneg _)
        · exact mul_pos (Real.exp_pos _) h
    have hsum_M0 : ∑ z : α × Bool, M0 z = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, M0, ↓reduceIte, Bool.false_eq_true]
      simpa using hp.2
    have hsum_M0' : ∑ z : α × Bool, M0' z = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, M0', ↓reduceIte, Bool.false_eq_true]
      simpa using hq.2
    classical
    let β := {z : α × Bool // 0 < M0 z}
    obtain ⟨a_max, _, ha_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a : α => |Real.log (p a / q a)|)
    have ha_ne : p a_max ≠ q a_max := by
      intro heq
      have h0 : |Real.log (p a_max / q a_max)| = 0 := by
        rw [heq, div_self (ne_of_gt (hpos a_max).2), Real.log_one, abs_zero]
      have hε_eq : ε = |Real.log (p a_max / q a_max)| := by
        rw [hε_def]; exact ha_max
      linarith
    have ha_mpos : 0 < M0 (a_max, true) := by
      simp only [M0, ↓reduceIte]
      unfold splitM splitM'
      apply mul_pos (Real.exp_pos _)
      unfold splitSign
      split_ifs with hle
      · have hlt : q a_max < p a_max := lt_of_le_of_ne hle (Ne.symm ha_ne)
        rw [one_mul]
        exact div_pos (by linarith) (by linarith [Real.one_lt_exp_iff.mpr hε_pos])
      · have hlt : p a_max < q a_max := lt_of_not_ge hle
        rw [show (-1 : ℝ) * ε = -ε by ring]
        exact div_pos_of_neg_of_neg (by linarith)
          (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -ε < 0)])
    have hβ_ne : Nonempty β := ⟨⟨(a_max, true), ha_mpos⟩⟩
    let M : β → ℝ := fun b => M0 b.1
    let M' : β → ℝ := fun b => M0' b.1
    have hM_pos : ∀ b : β, 0 < M b ∧ 0 < M' b := fun b => ⟨b.2, (hpos_iff b.1).mp b.2⟩
    have hsum_restrict : ∀ (f : α × Bool → ℝ), (∀ z, ¬ 0 < M0 z → f z = 0) →
        ∑ b : β, f b.1 = ∑ z : α × Bool, f z := by
      intro f hf
      have h1 : ∑ b ∈ (Finset.univ : Finset β), f b.1 =
          ∑ z ∈ Finset.univ.filter (fun z : α × Bool => 0 < M0 z), f z := by
        refine Finset.sum_nbij (fun b => b.1) ?_ ?_ ?_ ?_
        · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
        · intro b1 _ b2 _ h; exact Subtype.ext h
        · intro z hz
          exact ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h1]
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun z _ hz => ?_)
      exact hf z (fun hpz => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpz⟩))
    have hM_prob : IsProb M := by
      refine ⟨fun b => le_of_lt b.2, ?_⟩
      rw [hsum_restrict M0 (fun z hz => le_antisymm (not_lt.mp hz) (hM0_nn z)), hsum_M0]
    have hM'_prob : IsProb M' := by
      refine ⟨fun b => le_of_lt (hM_pos b).2, ?_⟩
      rw [hsum_restrict M0' (fun z hz => le_antisymm
        (not_lt.mp (fun h => hz ((hpos_iff z).mpr h))) (hM0'_nn z)), hsum_M0']
    have hlog_M : ∀ b : β,
        Real.log (M b / M' b) = -ε ∨ Real.log (M b / M' b) = 0 ∨ Real.log (M b / M' b) = ε := by
      intro ⟨⟨a, flag⟩, hbp⟩
      cases flag
      · right; left
        change Real.log ((p a - splitM p q ε a) / (q a - splitM' p q ε a)) = 0
        rw [(hsplit_props a).2.2.2.2]
        have hpos' : 0 < q a - splitM' p q ε a := by
          rw [← (hsplit_props a).2.2.2.2]; exact hbp
        rw [div_self (ne_of_gt hpos'), Real.log_one]
      · have hm'_pos : 0 < splitM' p q ε a := (hpos_iff (a, true)).mp hbp
        have hval : Real.log (M ⟨(a, true), hbp⟩ / M' ⟨(a, true), hbp⟩) =
            splitSign p q a * ε := by
          have hMeq : M ⟨(a, true), hbp⟩ = splitM p q ε a := rfl
          have hM'eq : M' ⟨(a, true), hbp⟩ = splitM' p q ε a := rfl
          rw [hMeq, hM'eq]
          unfold splitM
          rw [mul_div_cancel_right₀ _ (ne_of_gt hm'_pos), Real.log_exp]
        rw [hval]
        unfold splitSign
        split_ifs
        · right; right; ring
        · left; ring
    have hsym_eq : SymMaxDiv M M' = ε := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ (fun b _ => ?_)
        rcases hlog_M b with h | h | h <;> rw [h]
        · rw [abs_neg, abs_of_pos hε_pos]
        · rw [abs_zero]; exact le_of_lt hε_pos
        · rw [abs_of_pos hε_pos]
      · let b0 : β := ⟨(a_max, true), ha_mpos⟩
        have hle : |Real.log (M b0 / M' b0)| ≤ SymMaxDiv M M' :=
          Finset.le_sup' (f := fun b : β => |Real.log (M b / M' b)|) (Finset.mem_univ b0)
        have hlog0 : |Real.log (M b0 / M' b0)| = ε := by
          have hm'_pos : 0 < splitM' p q ε a_max := (hpos_iff (a_max, true)).mp ha_mpos
          have hMeq : M b0 = splitM p q ε a_max := rfl
          have hM'eq : M' b0 = splitM' p q ε a_max := rfl
          rw [hMeq, hM'eq]
          unfold splitM
          rw [mul_div_cancel_right₀ _ (ne_of_gt hm'_pos), Real.log_exp]
          unfold splitSign
          split_ifs
          · rw [one_mul, abs_of_pos hε_pos]
          · rw [show (-1 : ℝ) * ε = -ε by ring, abs_neg, abs_of_pos hε_pos]
        linarith
    have hanti : IsAntipodal M M' := ⟨ε, hε_pos, le_of_eq hsym_eq, hlog_M⟩
    have hkl_le : KLd p q ≤ KLd M M' := by
      have hkl_M : KLd M M' = ∑ z : α × Bool, M0 z * Real.log (M0 z / M0' z) := by
        unfold KLd
        exact hsum_restrict (fun z => M0 z * Real.log (M0 z / M0' z)) (fun z hz => by
          have hz0 : M0 z = 0 := le_antisymm (not_lt.mp hz) (hM0_nn z)
          simp [hz0])
      rw [hkl_M, Fintype.sum_prod_type]
      unfold KLd
      refine Finset.sum_le_sum (fun a _ => ?_)
      simp only [Fintype.sum_bool, M0, M0', ↓reduceIte, Bool.false_eq_true]
      have hfalse_zero : (p a - splitM p q ε a) *
          Real.log ((p a - splitM p q ε a) / (q a - splitM' p q ε a)) = 0 := by
        rw [(hsplit_props a).2.2.2.2]
        by_cases h0 : q a - splitM' p q ε a = 0
        · simp [h0]
        · rw [div_self h0, Real.log_one, mul_zero]
      rw [hfalse_zero, add_zero]
      have hpt : splitM p q ε a * Real.log (splitM p q ε a / splitM' p q ε a) -
          p a * Real.log (p a / q a) ≥ 0 :=
        split_kl_pointwise (hpos a).1 (hpos a).2 hε_pos (hbd_all a)
      linarith
    exact ⟨β, inferInstance, hβ_ne, M, M', hM_prob, hM'_prob, hM_pos, hanti, hsym_eq, hkl_le⟩

/-! ### Lemma 3.14 (KL Divergence of Antipodal Distributions is Symmetric) -/

def claim_19 : Prop :=
  ∀ (α : Type) [Fintype α] [Nonempty α] (M M' : α → ℝ),
    IsProb M → IsProb M' → (∀ a, 0 < M a ∧ 0 < M' a) → IsAntipodal M M' →
    KLd M M' = KLd M' M

theorem prove_claim_19 : claim_19 := by
  intro α _ _ M M' hM hM' hpos ⟨ε, hε, _, hMD⟩
  classical
  let Sp : Finset α := Finset.univ.filter (fun a => Real.log (M a / M' a) = ε)
  let Sn : Finset α := Finset.univ.filter (fun a => Real.log (M a / M' a) = -ε)
  let S0 : Finset α := Finset.univ.filter (fun a => Real.log (M a / M' a) = 0)
  have hd_pn : Disjoint Sp Sn := Finset.disjoint_filter.mpr (fun a _ h1 h2 => by linarith)
  have hd_p0 : Disjoint Sp S0 := Finset.disjoint_filter.mpr (fun a _ h1 h2 => by linarith)
  have hd_n0 : Disjoint Sn S0 := Finset.disjoint_filter.mpr (fun a _ h1 h2 => by linarith)
  have hunion : Sp ∪ Sn ∪ S0 = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Sp, Sn, S0]
    rcases hMD a with h | h | h
    · left; right; exact h
    · right; exact h
    · left; left; exact h
  have hsplit : ∀ f : α → ℝ,
      ∑ a : α, f a = (∑ a ∈ Sp, f a) + (∑ a ∈ Sn, f a) + ∑ a ∈ S0, f a := by
    intro f
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_p0, hd_n0⟩),
      Finset.sum_union hd_pn]
  have hM'_p : ∀ a ∈ Sp, M' a = Real.exp (-ε) * M a := by
    intro a ha
    have hlog : Real.log (M a / M' a) = ε := (Finset.mem_filter.mp ha).2
    have hrat : M a / M' a = Real.exp ε := by
      rw [← hlog, Real.exp_log (div_pos (hpos a).1 (hpos a).2)]
    have hm : M a = Real.exp ε * M' a := (div_eq_iff (ne_of_gt (hpos a).2)).mp hrat
    rw [hm, ← mul_assoc, ← Real.exp_add]; simp
  have hM'_n : ∀ a ∈ Sn, M' a = Real.exp ε * M a := by
    intro a ha
    have hlog : Real.log (M a / M' a) = -ε := (Finset.mem_filter.mp ha).2
    have hrat : M a / M' a = Real.exp (-ε) := by
      rw [← hlog, Real.exp_log (div_pos (hpos a).1 (hpos a).2)]
    have hm : M a = Real.exp (-ε) * M' a := (div_eq_iff (ne_of_gt (hpos a).2)).mp hrat
    rw [hm, ← mul_assoc, ← Real.exp_add]; simp
  have hM'_0 : ∀ a ∈ S0, M' a = M a := by
    intro a ha
    have hlog : Real.log (M a / M' a) = 0 := (Finset.mem_filter.mp ha).2
    have hrat : M a / M' a = 1 := by
      rw [← Real.exp_zero, ← hlog, Real.exp_log (div_pos (hpos a).1 (hpos a).2)]
    exact ((div_eq_one_iff_eq (ne_of_gt (hpos a).2)).mp hrat).symm
  set P : ℝ := ∑ a ∈ Sp, M a
  set Q : ℝ := ∑ a ∈ Sn, M a
  set R : ℝ := ∑ a ∈ S0, M a
  have hsum1 : P + Q + R = 1 := by rw [← hsplit M, hM.2]
  have hsum2 : Real.exp (-ε) * P + Real.exp ε * Q + R = 1 := by
    have h1 : ∑ a ∈ Sp, M' a = Real.exp (-ε) * P := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl hM'_p
    have h2 : ∑ a ∈ Sn, M' a = Real.exp ε * Q := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl hM'_n
    have h3 : ∑ a ∈ S0, M' a = R := Finset.sum_congr rfl hM'_0
    rw [← h1, ← h2, ← h3, ← hsplit M', hM'.2]
  have hPQ : P = Real.exp ε * Q := by
    have h1 : P * (1 - Real.exp (-ε)) = Q * (Real.exp ε - 1) := by linarith
    have h2 : Real.exp ε - 1 = Real.exp ε * (1 - Real.exp (-ε)) := by
      have hm : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
      linarith
    have hpos_fac : 0 < 1 - Real.exp (-ε) := by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -ε < 0)]
    rw [h2] at h1
    have h3 : (P - Real.exp ε * Q) * (1 - Real.exp (-ε)) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · linarith
  have hkl1 : KLd M M' = ε * (P - Q) := by
    unfold KLd
    rw [hsplit]
    have hp1 : ∑ a ∈ Sp, M a * Real.log (M a / M' a) = ε * P := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [(Finset.mem_filter.mp ha).2]; ring
    have hn1 : ∑ a ∈ Sn, M a * Real.log (M a / M' a) = -(ε * Q) := by
      rw [← neg_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [(Finset.mem_filter.mp ha).2]; ring
    have h01 : ∑ a ∈ S0, M a * Real.log (M a / M' a) = 0 := by
      refine Finset.sum_eq_zero (fun a ha => ?_)
      rw [(Finset.mem_filter.mp ha).2, mul_zero]
    rw [hp1, hn1, h01]; ring
  have hkl2 : KLd M' M = ε * (Real.exp ε * Q - Real.exp (-ε) * P) := by
    unfold KLd
    rw [hsplit]
    have hlog_inv : ∀ a : α, Real.log (M' a / M a) = -Real.log (M a / M' a) := by
      intro a
      rw [Real.log_div (ne_of_gt (hpos a).2) (ne_of_gt (hpos a).1),
        Real.log_div (ne_of_gt (hpos a).1) (ne_of_gt (hpos a).2)]
      ring
    have hp2 : ∑ a ∈ Sp, M' a * Real.log (M' a / M a) = -(ε * (Real.exp (-ε) * P)) := by
      have h1 : -(ε * (Real.exp (-ε) * P)) = (-(ε * Real.exp (-ε))) * P := by ring
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [hlog_inv a, (Finset.mem_filter.mp ha).2, hM'_p a ha]; ring
    have hn2 : ∑ a ∈ Sn, M' a * Real.log (M' a / M a) = ε * (Real.exp ε * Q) := by
      have h1 : ε * (Real.exp ε * Q) = (ε * Real.exp ε) * Q := by ring
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [hlog_inv a, (Finset.mem_filter.mp ha).2, hM'_n a ha]; ring
    have h02 : ∑ a ∈ S0, M' a * Real.log (M' a / M a) = 0 := by
      refine Finset.sum_eq_zero (fun a ha => ?_)
      rw [hlog_inv a, (Finset.mem_filter.mp ha).2, neg_zero, mul_zero]
    rw [hp2, hn2, h02]; ring
  rw [hkl1, hkl2, hPQ]
  have hm : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
  calc ε * (Real.exp ε * Q - Q) = ε * (Real.exp ε * Q - 1 * Q) := by ring
    _ = ε * (Real.exp ε * Q - (Real.exp (-ε) * Real.exp ε) * Q) := by rw [hm]
    _ = ε * (Real.exp ε * Q - Real.exp (-ε) * (Real.exp ε * Q)) := by ring

/-! ### Lemma 3.11 (KL Tight for Max-Divergent Pairs) -/

def claim_17 : Prop :=
  ∀ (α : Type) [Fintype α] (p q : α → ℝ) (ε : ℝ),
    0 ≤ ε → IsProb p → IsProb q → (∀ a, 0 < q a) → (∀ a, 0 < p a) →
    MaxDivd p q ε → MaxDivd q p ε →
    KLd p q ≤ ε * (Real.exp ε - 1) / 2

theorem prove_claim_17 : claim_17 := by
  intro α _ p q ε hε hp hq hq_pos hp_pos hpq hqp
  by_cases hne : Nonempty α
  · obtain ⟨β, _, _, M, M', hM, hM', hM_pos, hanti, hsym_eq, hkl_le⟩ :=
      prove_claim_18 α p q hp hq (fun a => ⟨hp_pos a, hq_pos a⟩)
    have hsym_pq_le : SymMaxDiv p q ≤ ε := by
      refine Finset.sup'_le _ _ (fun a _ => ?_)
      rw [abs_le]
      constructor
      · have h1 : Real.exp (-ε) ≤ p a / q a := by
          rw [Real.exp_neg, le_div_iff₀ (hq_pos a)]
          have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
          have := mul_le_mul_of_nonneg_left (hqp a) (inv_nonneg.mpr (le_of_lt hexp_pos))
          rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hexp_pos), one_mul] at this
        calc -ε = Real.log (Real.exp (-ε)) := (Real.log_exp (-ε)).symm
          _ ≤ Real.log (p a / q a) := Real.log_le_log (Real.exp_pos _) h1
      · have h1 : p a / q a ≤ Real.exp ε := (div_le_iff₀ (hq_pos a)).mpr (hpq a)
        calc Real.log (p a / q a) ≤ Real.log (Real.exp ε) :=
              Real.log_le_log (div_pos (hp_pos a) (hq_pos a)) h1
          _ = ε := Real.log_exp ε
    have hmax_M : MaxDivd M M' ε ∧ MaxDivd M' M ε := by
      constructor <;> intro b
      · have hb : |Real.log (M b / M' b)| ≤ ε := by
          have := Finset.le_sup' (f := fun x : β => |Real.log (M x / M' x)|) (Finset.mem_univ b)
          change |Real.log (M b / M' b)| ≤ SymMaxDiv M M' at this
          linarith
        have h1 := Real.exp_le_exp.mpr (abs_le.mp hb).2
        rw [Real.exp_log (div_pos (hM_pos b).1 (hM_pos b).2), div_le_iff₀ (hM_pos b).2] at h1
        exact h1
      · have hb : |Real.log (M b / M' b)| ≤ ε := by
          have := Finset.le_sup' (f := fun x : β => |Real.log (M x / M' x)|) (Finset.mem_univ b)
          change |Real.log (M b / M' b)| ≤ SymMaxDiv M M' at this
          linarith
        have h1 := Real.exp_le_exp.mpr (abs_le.mp hb).1
        rw [Real.exp_log (div_pos (hM_pos b).1 (hM_pos b).2), Real.exp_neg,
          le_div_iff₀ (hM_pos b).2] at h1
        have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hexp_pos)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hexp_pos), one_mul] at h2
    have hdrv := (prove_claim_16 β M M' ε hε hM hM'
      (fun b => (hM_pos b).2) (fun b => (hM_pos b).1) hmax_M.1 hmax_M.2).2
    have hsym := prove_claim_19 β M M' hM hM' hM_pos hanti
    linarith
  · have hsum0 : ∑ a : α, p a = 0 := Finset.sum_eq_zero (fun a _ => False.elim (hne ⟨a⟩))
    linarith [hp.2]

/-! ### Theorem 3.8 (DP ⇒ CDP) -/

def claim_14 : Prop :=
  ∀ (U α : Type) [DecidableEq U] [Fintype α] (n : ℕ)
    (M : (Fin n → U) → α → ℝ) (ε : ℝ),
    0 ≤ ε → IsPureDP M ε → IsCDPd M (ε * (Real.exp ε - 1) / 2) ε

theorem prove_claim_14 : claim_14 := by
  intro U α _ _ n M ε hε ⟨hprob, hdp⟩
  refine ⟨hprob, fun d d' hdd' => ?_⟩
  have hdd'_sym : hammingDist d' d = 1 := by rwa [hammingDist_comm]
  have hpq := hdp d d' hdd'
  have hqp := hdp d' d hdd'_sym
  have hkl : KLd (M d) (M d') ≤ ε * (Real.exp ε - 1) / 2 :=
    prove_claim_17 α (M d) (M d') ε hε (hprob d).1 (hprob d').1
      (hprob d').2 (hprob d).2 hpq hqp
  refine ⟨hkl, ?_⟩
  set μ0 : ℝ := KLd (M d) (M d') with hμ0_def
  have hbd : ∀ a : α, Real.log (M d a / M d' a) - μ0 ∈ Set.Icc (-ε - μ0) (ε - μ0) := by
    intro a
    have h1 : Real.log (M d a / M d' a) ≤ ε := by
      have hle : M d a / M d' a ≤ Real.exp ε := (div_le_iff₀ ((hprob d').2 a)).mpr (hpq a)
      calc Real.log (M d a / M d' a) ≤ Real.log (Real.exp ε) :=
            Real.log_le_log (div_pos ((hprob d).2 a) ((hprob d').2 a)) hle
        _ = ε := Real.log_exp ε
    have h2 : -ε ≤ Real.log (M d a / M d' a) := by
      have hle : Real.exp (-ε) ≤ M d a / M d' a := by
        rw [Real.exp_neg, le_div_iff₀ ((hprob d').2 a)]
        have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
        have := mul_le_mul_of_nonneg_left (hqp a) (inv_nonneg.mpr (le_of_lt hexp_pos))
        rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hexp_pos), one_mul] at this
      calc -ε = Real.log (Real.exp (-ε)) := (Real.log_exp (-ε)).symm
        _ ≤ Real.log (M d a / M d' a) := Real.log_le_log (Real.exp_pos _) hle
    exact ⟨by linarith, by linarith⟩
  have hmean : ∑ a : α, M d a * (Real.log (M d a / M d' a) - μ0) = 0 := by
    have h1 : ∑ a : α, M d a * (Real.log (M d a / M d' a) - μ0) =
        (∑ a : α, M d a * Real.log (M d a / M d' a)) - μ0 * ∑ a : α, M d a := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [h1, (hprob d).1.2, mul_one, hμ0_def]
    unfold KLd
    ring
  intro lam
  have hh := discrete_hoeffding (hprob d).1 hbd hmean lam
  have hhalf : (ε - μ0 - (-ε - μ0)) / 2 = ε := by ring
  rwa [hhalf] at hh


/-! ### Adaptive Composition Infrastructure & Theorem 1.1 (Advanced Composition) -/

theorem sum_pi_fin_succ {k : ℕ} {α : Fin (k + 1) → Type} [∀ i, Fintype (α i)]
    (F : ((i : Fin (k + 1)) → α i) → ℝ) :
    (∑ y : (i : Fin (k + 1)) → α i, F y) =
      ∑ y_init : (i : Fin k) → α i.castSucc, ∑ y_last : α (Fin.last k),
        F (Fin.snoc y_init y_last) := by
  let e : ((i : Fin k) → α i.castSucc) × α (Fin.last k) ≃ ((i : Fin (k + 1)) → α i) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun y => (fun i => y i.castSucc, y (Fin.last k))
      left_inv := fun ⟨y_init, y_last⟩ => by
        ext i
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun y => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc] }
  rw [← Fintype.sum_equiv e (fun p => F (e p)) F (fun _ => rfl), Fintype.sum_prod_type]
  rfl

theorem prefixOf_snoc_castSucc {k : ℕ} {α : Fin (k + 1) → Type}
    (y_init : (i : Fin k) → α i.castSucc) (y_last : α (Fin.last k)) (i : Fin k) :
    prefixOf i.castSucc (Fin.snoc y_init y_last) =
      prefixOf (α := fun j : Fin k => α j.castSucc) i y_init := by
  funext j
  exact Fin.snoc_castSucc y_last y_init ⟨j.1, Nat.lt_trans j.2 i.2⟩

theorem prefixOf_snoc_last {k : ℕ} {α : Fin (k + 1) → Type}
    (y_init : (i : Fin k) → α i.castSucc) (y_last : α (Fin.last k)) :
    prefixOf (Fin.last k) (Fin.snoc y_init y_last) = y_init := by
  funext j
  exact Fin.snoc_castSucc y_last y_init j

theorem adaptiveJoint_snoc {k : ℕ} {α : Fin (k + 1) → Type}
    (step : (i : Fin (k + 1)) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → α i → ℝ)
    (y_init : (i : Fin k) → α i.castSucc) (y_last : α (Fin.last k)) :
    adaptiveJoint step (Fin.snoc y_init y_last) =
      adaptiveJoint (α := fun i : Fin k => α i.castSucc)
        (fun i h => step i.castSucc h) y_init *
      step (Fin.last k) y_init y_last := by
  unfold adaptiveJoint
  rw [Fin.prod_univ_castSucc, Fin.snoc_last, prefixOf_snoc_last]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fin.snoc_castSucc, prefixOf_snoc_castSucc]

theorem adaptiveJoint_isProb {k : ℕ} {α : Fin k → Type} [∀ i, Fintype (α i)]
    (step : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → α i → ℝ)
    (hstep : ∀ i h, IsProb (step i h)) :
    IsProb (adaptiveJoint step) := by
  induction k with
  | zero =>
    refine ⟨fun y => by simp [adaptiveJoint], ?_⟩
    have huniq : Unique ((i : Fin 0) → α i) := inferInstance
    simp [adaptiveJoint]
  | succ k ih =>
    refine ⟨fun y => Finset.prod_nonneg (fun i _ => (hstep i _).1 _), ?_⟩
    rw [sum_pi_fin_succ]
    have hstep_init : ∀ (i : Fin k) h, IsProb (step i.castSucc h) := fun i h => hstep i.castSucc h
    have hprob_init := ih (fun i h => step i.castSucc h) hstep_init
    calc ∑ y_init, ∑ y_last, adaptiveJoint step (Fin.snoc y_init y_last)
        = ∑ y_init, ∑ y_last,
            adaptiveJoint (α := fun i : Fin k => α i.castSucc)
              (fun i h => step i.castSucc h) y_init * step (Fin.last k) y_init y_last := by
          refine Finset.sum_congr rfl (fun y_init _ => Finset.sum_congr rfl (fun y_last _ => ?_))
          exact adaptiveJoint_snoc step y_init y_last
      _ = ∑ y_init, adaptiveJoint (α := fun i : Fin k => α i.castSucc)
            (fun i h => step i.castSucc h) y_init * ∑ y_last, step (Fin.last k) y_init y_last := by
          refine Finset.sum_congr rfl (fun y_init _ => ?_)
          rw [← Finset.mul_sum]
      _ = ∑ y_init, adaptiveJoint (α := fun i : Fin k => α i.castSucc)
            (fun i h => step i.castSucc h) y_init := by
          refine Finset.sum_congr rfl (fun y_init _ => ?_)
          rw [(hstep (Fin.last k) y_init).2, mul_one]
      _ = 1 := hprob_init.2

theorem adaptive_martingale_mgf {k : ℕ} {α : Fin k → Type} [∀ i, Fintype (α i)]
    (step : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → α i → ℝ)
    (X : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → α i → ℝ)
    (τ : Fin k → ℝ)
    (hstep : ∀ i h, IsProb (step i h))
    (hsubG : ∀ i h lam, ∑ a, step i h a * Real.exp (lam * X i h a) ≤
      Real.exp (lam ^ 2 * (τ i) ^ 2 / 2)) :
    ∀ lam : ℝ,
      ∑ y : (i : Fin k) → α i,
        adaptiveJoint step y * Real.exp (lam * ∑ i : Fin k, X i (prefixOf i y) (y i)) ≤
      Real.exp (lam ^ 2 * (∑ i : Fin k, (τ i) ^ 2) / 2) := by
  induction k with
  | zero =>
    intro lam
    simp [adaptiveJoint]
  | succ k ih =>
    intro lam
    rw [sum_pi_fin_succ]
    let α_init : Fin k → Type := fun i => α i.castSucc
    let step_init : (i : Fin k) → ((j : Fin i.1) → α_init ⟨j.1, Nat.lt_trans j.2 i.2⟩) →
        α_init i → ℝ := fun i h => step i.castSucc h
    let X_init : (i : Fin k) → ((j : Fin i.1) → α_init ⟨j.1, Nat.lt_trans j.2 i.2⟩) →
        α_init i → ℝ := fun i h => X i.castSucc h
    let τ_init : Fin k → ℝ := fun i => τ i.castSucc
    have hprob_init := adaptiveJoint_isProb (α := α_init)
      step_init (fun i h => hstep i.castSucc h)
    have hinner : ∀ y_init : (i : Fin k) → α_init i,
        (∑ y_last : α (Fin.last k),
          adaptiveJoint step (Fin.snoc y_init y_last) *
            Real.exp (lam * ∑ i : Fin (k + 1),
              X i (prefixOf i (Fin.snoc y_init y_last)) (Fin.snoc y_init y_last i))) ≤
        adaptiveJoint step_init y_init *
          Real.exp (lam * ∑ i : Fin k, X_init i (prefixOf i y_init) (y_init i)) *
          Real.exp (lam ^ 2 * (τ (Fin.last k)) ^ 2 / 2) := by
      intro y_init
      have hterm : ∀ y_last : α (Fin.last k),
          adaptiveJoint step (Fin.snoc y_init y_last) *
            Real.exp (lam * ∑ i : Fin (k + 1),
              X i (prefixOf i (Fin.snoc y_init y_last)) (Fin.snoc y_init y_last i)) =
          (adaptiveJoint step_init y_init *
            Real.exp (lam * ∑ i : Fin k, X_init i (prefixOf i y_init) (y_init i))) *
            (step (Fin.last k) y_init y_last *
              Real.exp (lam * X (Fin.last k) y_init y_last)) := by
        intro y_last
        have hsnoc : adaptiveJoint step (Fin.snoc y_init y_last) =
            adaptiveJoint step_init y_init * step (Fin.last k) y_init y_last :=
          adaptiveJoint_snoc step y_init y_last
        rw [hsnoc, Fin.sum_univ_castSucc, Fin.snoc_last, prefixOf_snoc_last]
        have hsum_eq : ∑ i : Fin k,
            X i.castSucc (prefixOf i.castSucc (Fin.snoc y_init y_last))
              (Fin.snoc y_init y_last i.castSucc) =
            ∑ i : Fin k, X_init i (prefixOf i y_init) (y_init i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Fin.snoc_castSucc, prefixOf_snoc_castSucc]
        rw [hsum_eq, mul_add, Real.exp_add]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsubG (Fin.last k) y_init lam)
        (mul_nonneg (hprob_init.1 y_init) (Real.exp_nonneg _))
    have hih := ih (α := α_init) step_init X_init τ_init
      (fun i h => hstep i.castSucc h) (fun i h => hsubG i.castSucc h) lam
    calc ∑ y_init, ∑ y_last,
            adaptiveJoint step (Fin.snoc y_init y_last) *
              Real.exp (lam * ∑ i : Fin (k + 1),
                X i (prefixOf i (Fin.snoc y_init y_last)) (Fin.snoc y_init y_last i))
        ≤ ∑ y_init,
            (adaptiveJoint step_init y_init *
              Real.exp (lam * ∑ i : Fin k, X_init i (prefixOf i y_init) (y_init i))) *
            Real.exp (lam ^ 2 * (τ (Fin.last k)) ^ 2 / 2) :=
          Finset.sum_le_sum (fun y_init _ => hinner y_init)
      _ = (∑ y_init, adaptiveJoint step_init y_init *
            Real.exp (lam * ∑ i : Fin k, X_init i (prefixOf i y_init) (y_init i))) *
          Real.exp (lam ^ 2 * (τ (Fin.last k)) ^ 2 / 2) := by
          rw [← Finset.sum_mul]
      _ ≤ Real.exp (lam ^ 2 * (∑ i : Fin k, (τ_init i) ^ 2) / 2) *
          Real.exp (lam ^ 2 * (τ (Fin.last k)) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hih (Real.exp_nonneg _)
      _ = Real.exp (lam ^ 2 * (∑ i : Fin (k + 1), (τ i) ^ 2) / 2) := by
          rw [← Real.exp_add, Fin.sum_univ_castSucc]
          congr 1; ring

theorem adaptive_subprob_telescope {k : ℕ} {α : Fin k → Type} [∀ i, Fintype (α i)]
    (P sub : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → α i → ℝ)
    (δ' : ℝ)
    (hP : ∀ i h, IsProb (P i h))
    (hsub_nn : ∀ i h a, 0 ≤ sub i h a)
    (hsub_le : ∀ i h a, sub i h a ≤ P i h a)
    (hgap : ∀ i h, ∑ a, (P i h a - sub i h a) ≤ δ') :
    ∑ y : (i : Fin k) → α i, (adaptiveJoint P y - adaptiveJoint sub y) ≤ (k : ℝ) * δ' := by
  induction k with
  | zero =>
    simp [adaptiveJoint]
  | succ k ih =>
    let α_init : Fin k → Type := fun i => α i.castSucc
    let P_init : (i : Fin k) → ((j : Fin i.1) → α_init ⟨j.1, Nat.lt_trans j.2 i.2⟩) →
        α_init i → ℝ := fun i h => P i.castSucc h
    let sub_init : (i : Fin k) → ((j : Fin i.1) → α_init ⟨j.1, Nat.lt_trans j.2 i.2⟩) →
        α_init i → ℝ := fun i h => sub i.castSucc h
    have hP_init : IsProb (adaptiveJoint (α := α_init) P_init) :=
      adaptiveJoint_isProb (α := α_init) P_init (fun i h => hP i.castSucc h)
    have hsub_init_le : ∀ y_init, adaptiveJoint sub_init y_init ≤ adaptiveJoint P_init y_init := by
      intro y_init
      unfold adaptiveJoint
      exact Finset.prod_le_prod₀ (fun i _ => hsub_nn i.castSucc _ _) (fun i _ => hsub_le i.castSucc _ _)
    have hsub_init_nn : ∀ y_init, 0 ≤ adaptiveJoint sub_init y_init := by
      intro y_init
      unfold adaptiveJoint
      exact Finset.prod_nonneg (fun i _ => hsub_nn i.castSucc _ _)
    rw [sum_pi_fin_succ]
    have hsplit : ∀ y_init,
        (∑ y_last, (adaptiveJoint P (Fin.snoc y_init y_last) -
          adaptiveJoint sub (Fin.snoc y_init y_last))) =
        (adaptiveJoint P_init y_init - adaptiveJoint sub_init y_init) +
          adaptiveJoint sub_init y_init *
            ∑ y_last, (P (Fin.last k) y_init y_last - sub (Fin.last k) y_init y_last) := by
      intro y_init
      have hterm : ∀ y_last,
          adaptiveJoint P (Fin.snoc y_init y_last) - adaptiveJoint sub (Fin.snoc y_init y_last) =
          (adaptiveJoint P_init y_init - adaptiveJoint sub_init y_init) *
            P (Fin.last k) y_init y_last +
          adaptiveJoint sub_init y_init *
            (P (Fin.last k) y_init y_last - sub (Fin.last k) y_init y_last) := by
        intro y_last
        rw [adaptiveJoint_snoc P, adaptiveJoint_snoc sub]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [(hP (Fin.last k) y_init).2, mul_one]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 := ih P_init sub_init (fun i h => hP i.castSucc h)
      (fun i h => hsub_nn i.castSucc h) (fun i h => hsub_le i.castSucc h)
      (fun i h => hgap i.castSucc h)
    have h2 : ∑ y_init, adaptiveJoint sub_init y_init *
        ∑ y_last, (P (Fin.last k) y_init y_last - sub (Fin.last k) y_init y_last) ≤ δ' := by
      have hterm_le : ∀ y_init,
          adaptiveJoint sub_init y_init *
            ∑ y_last, (P (Fin.last k) y_init y_last - sub (Fin.last k) y_init y_last) ≤
          adaptiveJoint P_init y_init * δ' := by
        intro y_init
        have hgap_nn : 0 ≤ ∑ y_last,
            (P (Fin.last k) y_init y_last - sub (Fin.last k) y_init y_last) :=
          Finset.sum_nonneg (fun a _ => by linarith [hsub_le (Fin.last k) y_init a])
        have hδ_nn : 0 ≤ δ' := hgap_nn.trans (hgap (Fin.last k) y_init)
        calc adaptiveJoint sub_init y_init *
              ∑ y_last, (P (Fin.last k) y_init y_last - sub (Fin.last k) y_init y_last)
            ≤ adaptiveJoint sub_init y_init * δ' :=
              mul_le_mul_of_nonneg_left (hgap (Fin.last k) y_init) (hsub_init_nn y_init)
          _ ≤ adaptiveJoint P_init y_init * δ' :=
              mul_le_mul_of_nonneg_right (hsub_init_le y_init) hδ_nn
      calc _ ≤ ∑ y_init, adaptiveJoint P_init y_init * δ' :=
            Finset.sum_le_sum (fun y_init _ => hterm_le y_init)
        _ = (∑ y_init, adaptiveJoint P_init y_init) * δ' := by rw [← Finset.sum_mul]
        _ = δ' := by rw [hP_init.2, one_mul]
    push_cast
    linarith

theorem approxDP_couple_step {α : Type} [Fintype α] {P Q : α → ℝ} {ε δ' : ℝ}
    (hε : 0 ≤ ε) (_hδ' : 0 ≤ δ') (hP : IsProb P) (hQ : IsProb Q)
    (hPQ : ∀ S : Finset α, (∑ a ∈ S, P a) ≤ Real.exp ε * (∑ a ∈ S, Q a) + δ')
    (hQP : ∀ S : Finset α, (∑ a ∈ S, Q a) ≤ Real.exp ε * (∑ a ∈ S, P a) + δ') :
    ∃ (p q : α → ℝ) (γ : ℝ),
      (∀ a, 0 ≤ p a ∧ p a ≤ P a) ∧
      (∀ a, 0 ≤ q a ∧ q a ≤ Q a) ∧
      MaxDivd p q ε ∧ MaxDivd q p ε ∧
      0 ≤ γ ∧ γ ≤ δ' ∧ (∑ a, p a = 1 - γ) ∧ (∑ a, q a = 1 - γ) := by
  classical
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  let p0 : α → ℝ := fun a => min (P a) (Real.exp ε * Q a)
  let q0 : α → ℝ := fun a => min (Q a) (Real.exp ε * P a)
  have hp0_nn : ∀ a, 0 ≤ p0 a := fun a => le_min (hP.1 a) (mul_nonneg (Real.exp_nonneg _) (hQ.1 a))
  have hq0_nn : ∀ a, 0 ≤ q0 a := fun a => le_min (hQ.1 a) (mul_nonneg (Real.exp_nonneg _) (hP.1 a))
  have hp0_leP : ∀ a, p0 a ≤ P a := fun a => min_le_left _ _
  have hq0_leQ : ∀ a, q0 a ≤ Q a := fun a => min_le_left _ _
  have hp0_q0 : ∀ a, p0 a ≤ Real.exp ε * q0 a := by
    intro a
    by_cases h1 : Q a ≤ Real.exp ε * P a
    · have : q0 a = Q a := min_eq_left h1
      rw [this]; exact min_le_right _ _
    · have : q0 a = Real.exp ε * P a := min_eq_right (le_of_not_ge h1)
      rw [this]
      calc p0 a ≤ P a := min_le_left _ _
        _ = 1 * (1 * P a) := by ring
        _ ≤ Real.exp ε * (1 * P a) :=
            mul_le_mul_of_nonneg_right hexp1 (by linarith [hP.1 a])
        _ ≤ Real.exp ε * (Real.exp ε * P a) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp1 (hP.1 a))
              (Real.exp_nonneg _)
  have hq0_p0 : ∀ a, q0 a ≤ Real.exp ε * p0 a := by
    intro a
    by_cases h1 : P a ≤ Real.exp ε * Q a
    · have : p0 a = P a := min_eq_left h1
      rw [this]; exact min_le_right _ _
    · have : p0 a = Real.exp ε * Q a := min_eq_right (le_of_not_ge h1)
      rw [this]
      calc q0 a ≤ Q a := min_le_left _ _
        _ = 1 * (1 * Q a) := by ring
        _ ≤ Real.exp ε * (1 * Q a) :=
            mul_le_mul_of_nonneg_right hexp1 (by linarith [hQ.1 a])
        _ ≤ Real.exp ε * (Real.exp ε * Q a) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp1 (hQ.1 a))
              (Real.exp_nonneg _)
  have hdefP : 1 - ∑ a, p0 a ≤ δ' := by
    let S : Finset α := Finset.univ.filter (fun a => Real.exp ε * Q a < P a)
    have hS_eq : ∑ a ∈ S, (P a - p0 a) = ∑ a ∈ S, (P a - Real.exp ε * Q a) := by
      refine Finset.sum_congr rfl (fun a ha => ?_)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [p0, min_eq_right (le_of_lt ha)]
    have h1 : 1 - ∑ a, p0 a = (∑ a ∈ S, P a) - Real.exp ε * ∑ a ∈ S, Q a := by
      rw [← hP.2, ← Finset.sum_sub_distrib]
      have hsub : ∑ a : α, (P a - p0 a) = ∑ a ∈ S, (P a - p0 a) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun a _ ha => ?_)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
        simp only [p0, min_eq_left ha, sub_self]
      rw [hsub, hS_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1]
    linarith [hPQ S]
  have hdefQ : 1 - ∑ a, q0 a ≤ δ' := by
    let S : Finset α := Finset.univ.filter (fun a => Real.exp ε * P a < Q a)
    have hS_eq : ∑ a ∈ S, (Q a - q0 a) = ∑ a ∈ S, (Q a - Real.exp ε * P a) := by
      refine Finset.sum_congr rfl (fun a ha => ?_)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [q0, min_eq_right (le_of_lt ha)]
    have h1 : 1 - ∑ a, q0 a = (∑ a ∈ S, Q a) - Real.exp ε * ∑ a ∈ S, P a := by
      rw [← hQ.2, ← Finset.sum_sub_distrib]
      have hsub : ∑ a : α, (Q a - q0 a) = ∑ a ∈ S, (Q a - q0 a) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun a _ ha => ?_)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
        simp only [q0, min_eq_left ha, sub_self]
      rw [hsub, hS_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1]
    linarith [hQP S]
  have shrink : ∀ (u v : α → ℝ), (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ v a) →
      MaxDivd u v ε → MaxDivd v u ε → (∑ a, v a ≤ ∑ a, u a) →
      ∃ u' : α → ℝ, (∀ a, 0 ≤ u' a ∧ u' a ≤ u a) ∧ MaxDivd u' v ε ∧ MaxDivd v u' ε ∧
        ∑ a, u' a = ∑ a, v a := by
    intro u v hu hv huv hvu hsum
    by_cases heq : ∑ a, u a = ∑ a, v a
    · exact ⟨u, fun a => ⟨hu a, le_rfl⟩, huv, hvu, heq⟩
    · have hgap_pos : 0 < ∑ a, u a - ∑ a, v a := lt_of_le_of_ne (by linarith) (by
        intro h0; exact heq (by linarith))
      set D : ℝ := ∑ a, (u a - min (u a) (v a)) with hD_def
      have hD_ge : ∑ a, u a - ∑ a, v a ≤ D := by
        rw [hD_def, Finset.sum_sub_distrib]
        have hmin : ∑ a, min (u a) (v a) ≤ ∑ a, v a :=
          Finset.sum_le_sum (fun a _ => min_le_right _ _)
        linarith
      have hD_pos : 0 < D := lt_of_lt_of_le hgap_pos hD_ge
      set t : ℝ := (∑ a, u a - ∑ a, v a) / D with ht_def
      have ht0 : 0 ≤ t := div_nonneg (le_of_lt hgap_pos) (le_of_lt hD_pos)
      have ht1 : t ≤ 1 := (div_le_one hD_pos).mpr hD_ge
      let u' : α → ℝ := fun a => u a - t * (u a - min (u a) (v a))
      refine ⟨u', fun a => ?_, fun a => ?_, fun a => ?_, ?_⟩
      · have hdiff_nn : 0 ≤ u a - min (u a) (v a) := by linarith [min_le_left (u a) (v a)]
        have hmin_nn : 0 ≤ min (u a) (v a) := le_min (hu a) (hv a)
        constructor
        · have : t * (u a - min (u a) (v a)) ≤ 1 * (u a - min (u a) (v a)) :=
            mul_le_mul_of_nonneg_right ht1 hdiff_nn
          dsimp only [u']; linarith
        · dsimp only [u']; nlinarith
      · have hdiff_nn : 0 ≤ u a - min (u a) (v a) := by linarith [min_le_left (u a) (v a)]
        have : u' a ≤ u a := by dsimp only [u']; nlinarith
        exact this.trans (huv a)
      · have hdiff_nn : 0 ≤ u a - min (u a) (v a) := by linarith [min_le_left (u a) (v a)]
        have hge_min : min (u a) (v a) ≤ u' a := by
          have : t * (u a - min (u a) (v a)) ≤ 1 * (u a - min (u a) (v a)) :=
            mul_le_mul_of_nonneg_right ht1 hdiff_nn
          dsimp only [u']; linarith
        by_cases hle : u a ≤ v a
        · have : min (u a) (v a) = u a := min_eq_left hle
          rw [this] at hge_min
          exact (hvu a).trans (mul_le_mul_of_nonneg_left hge_min (Real.exp_nonneg _))
        · have : min (u a) (v a) = v a := min_eq_right (le_of_not_ge hle)
          rw [this] at hge_min
          calc v a = 1 * v a := by ring
            _ ≤ Real.exp ε * v a := mul_le_mul_of_nonneg_right hexp1 (hv a)
            _ ≤ Real.exp ε * u' a := mul_le_mul_of_nonneg_left hge_min (Real.exp_nonneg _)
      · dsimp only [u']
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hD_def, ht_def,
          div_mul_cancel₀ _ (ne_of_gt hD_pos)]
        ring
  rcases le_total (∑ a, p0 a) (∑ a, q0 a) with hle | hle
  · obtain ⟨q1, hq1_bd, hq1_p0, hp0_q1, hq1_sum⟩ := shrink q0 p0 hq0_nn hp0_nn hq0_p0 hp0_q0 hle
    refine ⟨p0, q1, 1 - ∑ a, p0 a, fun a => ⟨hp0_nn a, hp0_leP a⟩,
      fun a => ⟨(hq1_bd a).1, (hq1_bd a).2.trans (hq0_leQ a)⟩,
      hp0_q1, hq1_p0, ?_, hdefP, by ring, by linarith⟩
    have : ∑ a, p0 a ≤ 1 := by rw [← hP.2]; exact Finset.sum_le_sum (fun a _ => hp0_leP a)
    linarith
  · obtain ⟨p1, hp1_bd, hp1_q0, hq0_p1, hp1_sum⟩ := shrink p0 q0 hp0_nn hq0_nn hp0_q0 hq0_p0 hle
    refine ⟨p1, q0, 1 - ∑ a, q0 a,
      fun a => ⟨(hp1_bd a).1, (hp1_bd a).2.trans (hp0_leP a)⟩,
      fun a => ⟨hq0_nn a, hq0_leQ a⟩,
      hp1_q0, hq0_p1, ?_, hdefQ, by linarith, by ring⟩
    have : ∑ a, q0 a ≤ 1 := by rw [← hQ.2]; exact Finset.sum_le_sum (fun a _ => hq0_leQ a)
    linarith

theorem pureDP_step_subG {α : Type} [Fintype α] {p q : α → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hp : IsProb p) (hq : IsProb q)
    (hpq : MaxDivd p q ε) (hqp : MaxDivd q p ε) :
    let L : α → ℝ := fun a => if 0 < p a then Real.log (p a / q a) else 0
    let μ0 : ℝ := ∑ a, p a * L a
    μ0 ≤ ε * (Real.exp ε - 1) / 2 ∧
    ∀ lam : ℝ, ∑ a, p a * Real.exp (lam * (L a - μ0)) ≤ Real.exp (lam ^ 2 * ε ^ 2 / 2) := by
  intro L μ0
  classical
  have hpos_iff : ∀ a : α, 0 < p a ↔ 0 < q a := by
    intro a
    constructor <;> intro h
    · by_contra hle
      have hq0 : q a = 0 := le_antisymm (not_lt.mp hle) (hq.1 a)
      have := hpq a; rw [hq0, mul_zero] at this; linarith
    · by_contra hle
      have hp0 : p a = 0 := le_antisymm (not_lt.mp hle) (hp.1 a)
      have := hqp a; rw [hp0, mul_zero] at this; linarith
  let β := {a : α // 0 < p a}
  let pb : β → ℝ := fun b => p b.1
  let qb : β → ℝ := fun b => q b.1
  have hsum_res : ∀ (f : α → ℝ), (∀ a, ¬ 0 < p a → f a = 0) →
      ∑ b : β, f b.1 = ∑ a : α, f a := by
    intro f hf
    have h1 : ∑ b : β, f b.1 = ∑ a ∈ Finset.univ.filter (fun a : α => 0 < p a), f a := by
      refine Finset.sum_nbij (fun b => b.1) ?_ ?_ ?_ ?_
      · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
      · intro b1 _ b2 _ h; exact Subtype.ext h
      · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [h1]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun a _ ha => ?_)
    exact hf a (fun hpz => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpz⟩))
  have hpb : IsProb pb := ⟨fun b => le_of_lt b.2, by
    rw [hsum_res p (fun a ha => le_antisymm (not_lt.mp ha) (hp.1 a)), hp.2]⟩
  have hqb : IsProb qb := ⟨fun b => le_of_lt ((hpos_iff b.1).mp b.2), by
    rw [hsum_res q (fun a ha => le_antisymm
      (not_lt.mp (fun h => ha ((hpos_iff a).mpr h))) (hq.1 a)), hq.2]⟩
  have hμ_eq : μ0 = KLd pb qb := by
    unfold KLd
    symm
    have h1 : ∑ b : β, pb b * Real.log (pb b / qb b) = ∑ b : β, p b.1 * L b.1 := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [pb, qb, L, b.2, ↓reduceIte]
    rw [h1]
    exact hsum_res (fun a => p a * L a) (fun a ha => by
      have : p a = 0 := le_antisymm (not_lt.mp ha) (hp.1 a); simp [this])
  have hkl : μ0 ≤ ε * (Real.exp ε - 1) / 2 := by
    rw [hμ_eq]
    exact prove_claim_17 β pb qb ε hε hpb hqb
      (fun b => (hpos_iff b.1).mp b.2) (fun b => b.2)
      (fun b => hpq b.1) (fun b => hqp b.1)
  refine ⟨hkl, ?_⟩
  have hbd : ∀ a : α, L a - μ0 ∈ Set.Icc (-ε - μ0) (ε - μ0) := by
    intro a
    by_cases ha : 0 < p a
    · have hqa : 0 < q a := (hpos_iff a).mp ha
      have hL : L a = Real.log (p a / q a) := by simp [L, ha]
      rw [hL]
      have h1 : Real.log (p a / q a) ≤ ε := by
        have hle : p a / q a ≤ Real.exp ε := (div_le_iff₀ hqa).mpr (hpq a)
        calc Real.log (p a / q a) ≤ Real.log (Real.exp ε) := Real.log_le_log (div_pos ha hqa) hle
          _ = ε := Real.log_exp ε
      have h2 : -ε ≤ Real.log (p a / q a) := by
        have hle : Real.exp (-ε) ≤ p a / q a := by
          rw [Real.exp_neg, le_div_iff₀ hqa]
          have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
          have := mul_le_mul_of_nonneg_left (hqp a) (inv_nonneg.mpr (le_of_lt hexp_pos))
          rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hexp_pos), one_mul] at this
        calc -ε = Real.log (Real.exp (-ε)) := (Real.log_exp (-ε)).symm
          _ ≤ Real.log (p a / q a) := Real.log_le_log (Real.exp_pos _) hle
      exact ⟨by linarith, by linarith⟩
    · have hL : L a = 0 := by simp [L, ha]
      rw [hL]
      exact ⟨by linarith, by linarith⟩
  have hmean : ∑ a : α, p a * (L a - μ0) = 0 := by
    have h1 : ∑ a : α, p a * (L a - μ0) = (∑ a : α, p a * L a) - μ0 * ∑ a : α, p a := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [h1, hp.2, mul_one]; ring
  intro lam
  have hh := discrete_hoeffding hp hbd hmean lam
  have hhalf : (ε - μ0 - (-ε - μ0)) / 2 = ε := by ring
  rwa [hhalf] at hh

theorem adaptive_pureDP_bound {k : ℕ} {α : Fin k → Type} [∀ i, Fintype (α i)]
    (P Q : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → α i → ℝ)
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hP : ∀ i h, IsProb (P i h)) (hQ : ∀ i h, IsProb (Q i h))
    (hPQ : ∀ i h, MaxDivd (P i h) (Q i h) ε) (hQP : ∀ i h, MaxDivd (Q i h) (P i h) ε) :
    ∀ S : Finset ((i : Fin k) → α i),
      (∑ y ∈ S, adaptiveJoint P y) ≤
        Real.exp (Real.sqrt (2 * (k : ℝ) * Real.log (1 / δ)) * ε +
          (k : ℝ) * ε * (Real.exp ε - 1) / 2) * (∑ y ∈ S, adaptiveJoint Q y) + δ := by
  intro S
  classical
  set ε' : ℝ := Real.sqrt (2 * (k : ℝ) * Real.log (1 / δ)) * ε +
    (k : ℝ) * ε * (Real.exp ε - 1) / 2 with hε'_def
  have hP_joint := adaptiveJoint_isProb P hP
  have hQ_joint := adaptiveJoint_isProb Q hQ
  by_cases hke : k = 0 ∨ ε = 0
  · have hP_le_Q : ∀ y, adaptiveJoint P y ≤ adaptiveJoint Q y := by
      intro y
      rcases hke with rfl | rfl
      · simp [adaptiveJoint]
      · unfold adaptiveJoint
        exact Finset.prod_le_prod₀ (fun i _ => (hP i (prefixOf i y)).1 (y i))
          (fun i _ => by have := hPQ i (prefixOf i y) (y i); simpa using this)
    have hε'_nn : 0 ≤ ε' := by
      rw [hε'_def]
      rcases hke with rfl | rfl <;> simp
    have hexp1 : 1 ≤ Real.exp ε' := Real.one_le_exp hε'_nn
    have hsumQ_nn : 0 ≤ ∑ y ∈ S, adaptiveJoint Q y := Finset.sum_nonneg (fun y _ => hQ_joint.1 y)
    have hsum_le : ∑ y ∈ S, adaptiveJoint P y ≤ ∑ y ∈ S, adaptiveJoint Q y :=
      Finset.sum_le_sum (fun y _ => hP_le_Q y)
    nlinarith
  · push Not at hke
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hke.1)
    have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hke.2)
    let L : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → α i → ℝ :=
      fun i h a => if 0 < P i h a then Real.log (P i h a / Q i h a) else 0
    let μ_s : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → ℝ :=
      fun i h => ∑ a, P i h a * L i h a
    let Z : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → α i → ℝ :=
      fun i h a => L i h a - μ_s i h
    have hstep_sg : ∀ i h, μ_s i h ≤ ε * (Real.exp ε - 1) / 2 ∧
        ∀ lam, ∑ a, P i h a * Real.exp (lam * Z i h a) ≤ Real.exp (lam ^ 2 * ε ^ 2 / 2) :=
      fun i h => pureDP_step_subG hε (hP i h) (hQ i h) (hPQ i h) (hQP i h)
    have hmart := adaptive_martingale_mgf P Z (fun _ => ε) hP (fun i h => (hstep_sg i h).2)
    set Ztot : ((i : Fin k) → α i) → ℝ := fun y => ∑ i : Fin k, Z i (prefixOf i y) (y i)
    set τtot : ℝ := Real.sqrt (k : ℝ) * ε with hτtot_def
    have hτtot_pos : 0 < τtot := by positivity
    have hτtot_sq : ∑ _i : Fin k, ε ^ 2 = τtot ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hτtot_def,
        mul_pow, Real.sq_sqrt (le_of_lt hk_pos)]
    have hZ_mgf : ∀ lam : ℝ, ∑ y, adaptiveJoint P y * Real.exp (lam * Ztot y) ≤
        Real.exp (lam ^ 2 * τtot ^ 2 / 2) := by
      intro lam
      have h := hmart lam
      rwa [hτtot_sq] at h
    set t : ℝ := Real.sqrt (2 * Real.log (1 / δ)) with ht_def
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    let B : Finset ((i : Fin k) → α i) := Finset.univ.filter (fun y => t * τtot ≤ Ztot y)
    have hB_prob : ∑ y ∈ B, adaptiveJoint P y ≤ δ := by
      let _ : MeasurableSpace ((i : Fin k) → α i) := ⊤
      have _ : MeasureTheory.IsProbabilityMeasure (discreteMeasure (adaptiveJoint P)) :=
        discreteMeasure_isProb hP_joint
      have hsg := subG_discreteMeasure_of_sum hP_joint hZ_mgf
      have htail := tail_up hτtot_pos hsg ht_nn
      have hmeas_eq : (discreteMeasure (adaptiveJoint P)).real {y | t * τtot ≤ Ztot y} =
          ∑ y ∈ B, adaptiveJoint P y := by
        rw [MeasureTheory.measureReal_def]
        change (MeasureTheory.Measure.sum (fun y => ENNReal.ofReal (adaptiveJoint P y) •
          MeasureTheory.Measure.dirac y) {y | t * τtot ≤ Ztot y}).toReal =
          ∑ y ∈ B, adaptiveJoint P y
        have hmset : MeasurableSet {y : (i : Fin k) → α i | t * τtot ≤ Ztot y} := trivial
        rw [MeasureTheory.Measure.sum_apply _ hmset, tsum_fintype]
        simp only [FunLike.coe_smul, Pi.smul_apply,
          MeasureTheory.Measure.dirac_apply' _ hmset,
          Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun y _ => hP_joint.1 y),
          ENNReal.toReal_ofReal (Finset.sum_nonneg (fun y _ => hP_joint.1 y))]
      rw [hmeas_eq] at htail
      have hexp_eq : Real.exp (-(t ^ 2) / 2) = δ := by
        rw [ht_def, Real.sq_sqrt (by positivity)]
        have h1 : -(2 * Real.log (1 / δ)) / 2 = Real.log δ := by
          rw [one_div, Real.log_inv]; ring
        rw [h1, Real.exp_log hδ0]
      rwa [hexp_eq] at htail
    have hgood : ∀ y, y ∉ B → adaptiveJoint P y ≤ Real.exp ε' * adaptiveJoint Q y := by
      intro y hy
      by_cases hPy : adaptiveJoint P y = 0
      · rw [hPy]; exact mul_nonneg (Real.exp_nonneg _) (hQ_joint.1 y)
      · have hPy_pos : 0 < adaptiveJoint P y := lt_of_le_of_ne (hP_joint.1 y) (Ne.symm hPy)
        have hstep_pos : ∀ i : Fin k, 0 < P i (prefixOf i y) (y i) ∧ 0 < Q i (prefixOf i y) (y i) := by
          intro i
          have hp_pos : 0 < P i (prefixOf i y) (y i) := by
            by_contra hle
            have h0 : P i (prefixOf i y) (y i) = 0 :=
              le_antisymm (not_lt.mp hle) ((hP i _).1 _)
            have hprod0 : adaptiveJoint P y = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) h0
            linarith
          have hq_pos : 0 < Q i (prefixOf i y) (y i) := by
            by_contra hle
            have h0 : Q i (prefixOf i y) (y i) = 0 :=
              le_antisymm (not_lt.mp hle) ((hQ i _).1 _)
            have := hPQ i (prefixOf i y) (y i); rw [h0, mul_zero] at this; linarith
          exact ⟨hp_pos, hq_pos⟩
        have hZ_lt : Ztot y < t * τtot := by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hy
          exact hy
        have hμ_sum : ∑ i : Fin k, μ_s i (prefixOf i y) ≤ (k : ℝ) * ε * (Real.exp ε - 1) / 2 := by
          calc ∑ i : Fin k, μ_s i (prefixOf i y)
              ≤ ∑ _i : Fin k, ε * (Real.exp ε - 1) / 2 :=
                Finset.sum_le_sum (fun i _ => (hstep_sg i _).1)
            _ = (k : ℝ) * ε * (Real.exp ε - 1) / 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have hprod_eq : adaptiveJoint P y / adaptiveJoint Q y =
            Real.exp (∑ i : Fin k, L i (prefixOf i y) (y i)) := by
          unfold adaptiveJoint
          rw [← Finset.prod_div_distrib, Real.exp_sum]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          simp only [L, (hstep_pos i).1, ↓reduceIte]
          rw [Real.exp_log (div_pos (hstep_pos i).1 (hstep_pos i).2)]
        have hL_sum : ∑ i : Fin k, L i (prefixOf i y) (y i) =
            Ztot y + ∑ i : Fin k, μ_s i (prefixOf i y) := by
          simp only [Ztot, Z, Finset.sum_sub_distrib]; ring
        have hmul_eq : t * τtot = Real.sqrt (2 * (k : ℝ) * Real.log (1 / δ)) * ε := by
          rw [ht_def, hτtot_def, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
          congr 2; ring
        have hL_le : ∑ i : Fin k, L i (prefixOf i y) (y i) ≤ ε' := by
          rw [hL_sum, hε'_def, ← hmul_eq]; linarith
        have hQ_pos : 0 < adaptiveJoint Q y :=
          Finset.prod_pos (fun i _ => (hstep_pos i).2)
        have hdiv_le : adaptiveJoint P y / adaptiveJoint Q y ≤ Real.exp ε' := by
          rw [hprod_eq]; exact Real.exp_le_exp.mpr hL_le
        exact (div_le_iff₀ hQ_pos).mp hdiv_le
    have hsplit_S : ∑ y ∈ S, adaptiveJoint P y =
        (∑ y ∈ S \ B, adaptiveJoint P y) + ∑ y ∈ S ∩ B, adaptiveJoint P y := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S B), Finset.sdiff_union_inter]
    rw [hsplit_S]
    have hpart1 : ∑ y ∈ S ∩ B, adaptiveJoint P y ≤ δ :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun y _ _ => hP_joint.1 y)).trans hB_prob
    have hpart2 : ∑ y ∈ S \ B, adaptiveJoint P y ≤
        Real.exp ε' * ∑ y ∈ S, adaptiveJoint Q y := by
      calc ∑ y ∈ S \ B, adaptiveJoint P y
          ≤ ∑ y ∈ S \ B, Real.exp ε' * adaptiveJoint Q y :=
            Finset.sum_le_sum (fun y hy => hgood y (Finset.mem_sdiff.mp hy).2)
        _ = Real.exp ε' * ∑ y ∈ S \ B, adaptiveJoint Q y := by rw [← Finset.mul_sum]
        _ ≤ Real.exp ε' * ∑ y ∈ S, adaptiveJoint Q y :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                (fun y _ _ => hQ_joint.1 y))
              (Real.exp_nonneg _)
    linarith

/-! ### Theorem 1.1 (Advanced Composition) -/

def claim_1 : Prop :=
  ∀ (k : ℕ) (ε δ δ' : ℝ), 0 ≤ ε → 0 < δ → δ ≤ 1 → 0 ≤ δ' →
    ∀ (U : Type) [DecidableEq U] (n : ℕ) (α : Fin k → Type) [∀ i, Fintype (α i)]
      (M : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) →
        (Fin n → U) → α i → ℝ)
      (x_db y_db : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → (Fin n → U)),
      (∀ i h, IsApproxDP (M i h) ε δ') →
      (∀ i h, hammingDist (x_db i h) (y_db i h) = 1) →
      let U_joint := adaptiveJoint (fun i h => M i h (x_db i h))
      let V_joint := adaptiveJoint (fun i h => M i h (y_db i h))
      let ε' := Real.sqrt (2 * (k : ℝ) * Real.log (1 / δ)) * ε +
        (k : ℝ) * ε * (Real.exp ε - 1) / 2
      ∀ S : Finset ((i : Fin k) → α i),
        (∑ y ∈ S, U_joint y) ≤ Real.exp ε' * (∑ y ∈ S, V_joint y) + ((k : ℝ) * δ' + δ) ∧
        (∑ y ∈ S, V_joint y) ≤ Real.exp ε' * (∑ y ∈ S, U_joint y) + ((k : ℝ) * δ' + δ)

theorem adaptive_approxDP_one_dir {k : ℕ} {ε δ δ' : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδ' : 0 ≤ δ')
    {α : Fin k → Type} [∀ i, Fintype (α i)]
    (P Q : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → α i → ℝ)
    (hP : ∀ i h, IsProb (P i h)) (hQ : ∀ i h, IsProb (Q i h))
    (hPQ : ∀ i h (S : Finset (α i)), (∑ a ∈ S, P i h a) ≤ Real.exp ε * (∑ a ∈ S, Q i h a) + δ')
    (hQP : ∀ i h (S : Finset (α i)), (∑ a ∈ S, Q i h a) ≤ Real.exp ε * (∑ a ∈ S, P i h a) + δ') :
    ∀ S : Finset ((i : Fin k) → α i),
      (∑ y ∈ S, adaptiveJoint P y) ≤
        Real.exp (Real.sqrt (2 * (k : ℝ) * Real.log (1 / δ)) * ε +
          (k : ℝ) * ε * (Real.exp ε - 1) / 2) * (∑ y ∈ S, adaptiveJoint Q y) +
        ((k : ℝ) * δ' + δ) := by
  intro S
  classical
  have hcouple : ∀ (i : Fin k) (h : (j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩),
      ∃ (p q : α i → ℝ) (γ : ℝ),
        (∀ a, 0 ≤ p a ∧ p a ≤ P i h a) ∧
        (∀ a, 0 ≤ q a ∧ q a ≤ Q i h a) ∧
        MaxDivd p q ε ∧ MaxDivd q p ε ∧
        0 ≤ γ ∧ γ ≤ δ' ∧ (∑ a, p a = 1 - γ) ∧ (∑ a, q a = 1 - γ) :=
    fun i h => approxDP_couple_step hε hδ' (hP i h) (hQ i h) (hPQ i h) (hQP i h)
  let p_sub : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → α i → ℝ :=
    fun i h => (hcouple i h).choose
  let q_sub : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → α i → ℝ :=
    fun i h => (hcouple i h).choose_spec.choose
  let γ_sub : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → ℝ :=
    fun i h => (hcouple i h).choose_spec.choose_spec.choose
  have hspec := fun i h => (hcouple i h).choose_spec.choose_spec.choose_spec
  let α' : Fin k → Type := fun i => Option (α i)
  let P_ext : (i : Fin k) → ((j : Fin i.1) → α' ⟨j.1, Nat.lt_trans j.2 i.2⟩) → α' i → ℝ :=
    fun i h o =>
      if hall : ∀ j, (h j).isSome then
        let h0 : (j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩ := fun j => (h j).get (hall j)
        match o with
        | some a => p_sub i h0 a
        | none => γ_sub i h0
      else
        match o with
        | some _ => 0
        | none => 1
  let Q_ext : (i : Fin k) → ((j : Fin i.1) → α' ⟨j.1, Nat.lt_trans j.2 i.2⟩) → α' i → ℝ :=
    fun i h o =>
      if hall : ∀ j, (h j).isSome then
        let h0 : (j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩ := fun j => (h j).get (hall j)
        match o with
        | some a => q_sub i h0 a
        | none => γ_sub i h0
      else
        match o with
        | some _ => 0
        | none => 1
  have hP_ext : ∀ i h, IsProb (P_ext i h) := by
    intro i h
    dsimp only [P_ext]
    split_ifs with hall
    · set h0 := fun j => (h j).get (hall j)
      refine ⟨fun o => ?_, ?_⟩
      · cases o with
        | none => exact (hspec i h0).2.2.2.2.1
        | some a => exact ((hspec i h0).1 a).1
      · rw [Fintype.sum_option, (hspec i h0).2.2.2.2.2.2.1]; ring
    · refine ⟨fun o => by cases o <;> norm_num, ?_⟩
      rw [Fintype.sum_option]; simp
  have hQ_ext : ∀ i h, IsProb (Q_ext i h) := by
    intro i h
    dsimp only [Q_ext]
    split_ifs with hall
    · set h0 := fun j => (h j).get (hall j)
      refine ⟨fun o => ?_, ?_⟩
      · cases o with
        | none => exact (hspec i h0).2.2.2.2.1
        | some a => exact ((hspec i h0).2.1 a).1
      · rw [Fintype.sum_option, (hspec i h0).2.2.2.2.2.2.2]; ring
    · refine ⟨fun o => by cases o <;> norm_num, ?_⟩
      rw [Fintype.sum_option]; simp
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hPQ_ext : ∀ i h, MaxDivd (P_ext i h) (Q_ext i h) ε := by
    intro i h o
    dsimp only [P_ext, Q_ext]
    split_ifs with hall
    · set h0 := fun j => (h j).get (hall j)
      cases o with
      | none =>
        have hγ := (hspec i h0).2.2.2.2.1
        nlinarith
      | some a => exact (hspec i h0).2.2.1 a
    · cases o with
      | none => linarith
      | some _ => simp
  have hQP_ext : ∀ i h, MaxDivd (Q_ext i h) (P_ext i h) ε := by
    intro i h o
    dsimp only [P_ext, Q_ext]
    split_ifs with hall
    · set h0 := fun j => (h j).get (hall j)
      cases o with
      | none =>
        have hγ := (hspec i h0).2.2.2.2.1
        nlinarith
      | some a => exact (hspec i h0).2.2.2.1 a
    · cases o with
      | none => linarith
      | some _ => simp
  let embed : ((i : Fin k) → α i) → ((i : Fin k) → α' i) := fun y i => some (y i)
  have hembed_inj : Function.Injective embed := by
    intro y1 y2 h
    funext i
    have := congrFun h i
    exact Option.some.inj this
  have hP_emb : ∀ y, adaptiveJoint P_ext (embed y) = adaptiveJoint p_sub y := by
    intro y
    unfold adaptiveJoint
    refine Finset.prod_congr rfl (fun i _ => ?_)
    dsimp only [P_ext, embed]
    split_ifs with hall
    · rfl
    · exfalso; exact hall (fun _ => rfl)
  have hQ_emb : ∀ y, adaptiveJoint Q_ext (embed y) = adaptiveJoint q_sub y := by
    intro y
    unfold adaptiveJoint
    refine Finset.prod_congr rfl (fun i _ => ?_)
    dsimp only [Q_ext, embed]
    split_ifs with hall
    · rfl
    · exfalso; exact hall (fun _ => rfl)
  have hpure := adaptive_pureDP_bound P_ext Q_ext ε δ hε hδ0 hδ1 hP_ext hQ_ext hPQ_ext hQP_ext
    (S.image embed)
  rw [Finset.sum_image (fun x _ y _ h => hembed_inj h),
    Finset.sum_image (fun x _ y _ h => hembed_inj h)] at hpure
  simp_rw [hP_emb, hQ_emb] at hpure
  have htel := adaptive_subprob_telescope P p_sub δ' hP
    (fun i h a => ((hspec i h).1 a).1)
    (fun i h a => ((hspec i h).1 a).2)
    (fun i h => by
      rw [Finset.sum_sub_distrib, (hP i h).2, (hspec i h).2.2.2.2.2.2.1]
      linarith [(hspec i h).2.2.2.2.2.1])
  have hP_diff_nn : ∀ y, 0 ≤ adaptiveJoint P y - adaptiveJoint p_sub y := by
    intro y
    have hle : adaptiveJoint p_sub y ≤ adaptiveJoint P y := by
      unfold adaptiveJoint
      exact Finset.prod_le_prod₀ (fun i _ => ((hspec i (prefixOf i y)).1 (y i)).1)
        (fun i _ => ((hspec i (prefixOf i y)).1 (y i)).2)
    linarith
  have hS_tel : (∑ y ∈ S, adaptiveJoint P y) - (∑ y ∈ S, adaptiveJoint p_sub y) ≤ (k : ℝ) * δ' := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun y _ _ => hP_diff_nn y)).trans htel
  have hQ_le : ∑ y ∈ S, adaptiveJoint q_sub y ≤ ∑ y ∈ S, adaptiveJoint Q y := by
    refine Finset.sum_le_sum (fun y _ => ?_)
    unfold adaptiveJoint
    exact Finset.prod_le_prod₀ (fun i _ => ((hspec i (prefixOf i y)).2.1 (y i)).1)
      (fun i _ => ((hspec i (prefixOf i y)).2.1 (y i)).2)
  have hexp_nn : 0 ≤ Real.exp (Real.sqrt (2 * (k : ℝ) * Real.log (1 / δ)) * ε +
      (k : ℝ) * ε * (Real.exp ε - 1) / 2) := Real.exp_nonneg _
  have hmul_Q := mul_le_mul_of_nonneg_left hQ_le hexp_nn
  linarith

theorem prove_claim_1 : claim_1 := by
  intro k ε δ δ' hε hδ0 hδ1 hδ' U _ n α _ M x_db y_db hdp hadj
  dsimp only
  intro S
  have hdir1 := adaptive_approxDP_one_dir hε hδ0 hδ1 hδ'
    (fun i h => M i h (x_db i h)) (fun i h => M i h (y_db i h))
    (fun i h => (hdp i h).1 (x_db i h)) (fun i h => (hdp i h).1 (y_db i h))
    (fun i h => (hdp i h).2 (x_db i h) (y_db i h) (hadj i h))
    (fun i h => (hdp i h).2 (y_db i h) (x_db i h) (by rw [hammingDist_comm]; exact hadj i h)) S
  have hdir2 := adaptive_approxDP_one_dir hε hδ0 hδ1 hδ'
    (fun i h => M i h (y_db i h)) (fun i h => M i h (x_db i h))
    (fun i h => (hdp i h).1 (y_db i h)) (fun i h => (hdp i h).1 (x_db i h))
    (fun i h => (hdp i h).2 (y_db i h) (x_db i h) (by rw [hammingDist_comm]; exact hadj i h))
    (fun i h => (hdp i h).2 (x_db i h) (y_db i h) (hadj i h)) S
  exact ⟨hdir1, hdir2⟩


/-! ### Theorem 3.7 (Composition of CDP) -/

def claim_12 : Prop :=
  ∀ (k : ℕ) (μ τ : Fin k → ℝ), (∀ i, 0 ≤ μ i) → (∀ i, 0 ≤ τ i) →
    ∀ (U : Type) [DecidableEq U] (n : ℕ) (α : Fin k → Type) [∀ i, Fintype (α i)]
      (M : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) →
        (Fin n → U) → α i → ℝ)
      (x_db y_db : (i : Fin k) → ((j : Fin i.1) → α ⟨j.1, Nat.lt_trans j.2 i.2⟩) → (Fin n → U)),
      (∀ i h, IsCDPd (M i h) (μ i) (τ i)) →
      (∀ i h, hammingDist (x_db i h) (y_db i h) = 1) →
      DsubGd (adaptiveJoint (fun i h => M i h (x_db i h)))
        (adaptiveJoint (fun i h => M i h (y_db i h)))
        (∑ i : Fin k, μ i) (Real.sqrt (∑ i : Fin k, (τ i) ^ 2))

theorem nonadaptive_kld_eq {k : ℕ} {α : Fin k → Type} [∀ i, Fintype (α i)]
    (P Q : (i : Fin k) → α i → ℝ)
    (hP : ∀ i, IsProb (P i))
    (hP_pos : ∀ i a, 0 < P i a) (hQ_pos : ∀ i a, 0 < Q i a) :
    KLd (adaptiveJoint (fun i _ => P i)) (adaptiveJoint (fun i _ => Q i)) =
      ∑ i : Fin k, KLd (P i) (Q i) := by
  induction k with
  | zero =>
    unfold KLd adaptiveJoint
    have huniq : Unique ((i : Fin 0) → α i) := inferInstance
    simp
  | succ k ih =>
    let α_init : Fin k → Type := fun i => α i.castSucc
    let P_init : (i : Fin k) → α_init i → ℝ := fun i => P i.castSucc
    let Q_init : (i : Fin k) → α_init i → ℝ := fun i => Q i.castSucc
    have hprob_init : IsProb (adaptiveJoint (α := α_init) (fun i _ => P_init i)) :=
      adaptiveJoint_isProb (α := α_init) (fun i _ => P_init i) (fun i _ => hP i.castSucc)
    have hposP_init : ∀ y_init, 0 < adaptiveJoint (α := α_init) (fun i _ => P_init i) y_init :=
      fun y_init => Finset.prod_pos (fun i _ => hP_pos i.castSucc (y_init i))
    have hposQ_init : ∀ y_init, 0 < adaptiveJoint (α := α_init) (fun i _ => Q_init i) y_init :=
      fun y_init => Finset.prod_pos (fun i _ => hQ_pos i.castSucc (y_init i))
    unfold KLd
    rw [sum_pi_fin_succ]
    have hinner : ∀ y_init : (i : Fin k) → α_init i,
        (∑ y_last : α (Fin.last k),
          adaptiveJoint (fun i _ => P i) (Fin.snoc y_init y_last) *
            Real.log (adaptiveJoint (fun i _ => P i) (Fin.snoc y_init y_last) /
              adaptiveJoint (fun i _ => Q i) (Fin.snoc y_init y_last))) =
        adaptiveJoint (α := α_init) (fun i _ => P_init i) y_init *
          Real.log (adaptiveJoint (α := α_init) (fun i _ => P_init i) y_init /
            adaptiveJoint (α := α_init) (fun i _ => Q_init i) y_init) +
        adaptiveJoint (α := α_init) (fun i _ => P_init i) y_init *
          KLd (P (Fin.last k)) (Q (Fin.last k)) := by
      intro y_init
      have hterm : ∀ y_last : α (Fin.last k),
          adaptiveJoint (fun i _ => P i) (Fin.snoc y_init y_last) *
            Real.log (adaptiveJoint (fun i _ => P i) (Fin.snoc y_init y_last) /
              adaptiveJoint (fun i _ => Q i) (Fin.snoc y_init y_last)) =
          (adaptiveJoint (α := α_init) (fun i _ => P_init i) y_init *
            Real.log (adaptiveJoint (α := α_init) (fun i _ => P_init i) y_init /
              adaptiveJoint (α := α_init) (fun i _ => Q_init i) y_init)) *
            P (Fin.last k) y_last +
          adaptiveJoint (α := α_init) (fun i _ => P_init i) y_init *
            (P (Fin.last k) y_last * Real.log (P (Fin.last k) y_last / Q (Fin.last k) y_last)) := by
        intro y_last
        have hP_snoc : adaptiveJoint (fun i _ => P i) (Fin.snoc y_init y_last) =
            adaptiveJoint (α := α_init) (fun i _ => P_init i) y_init * P (Fin.last k) y_last :=
          adaptiveJoint_snoc (fun i _ => P i) y_init y_last
        have hQ_snoc : adaptiveJoint (fun i _ => Q i) (Fin.snoc y_init y_last) =
            adaptiveJoint (α := α_init) (fun i _ => Q_init i) y_init * Q (Fin.last k) y_last :=
          adaptiveJoint_snoc (fun i _ => Q i) y_init y_last
        rw [hP_snoc, hQ_snoc, mul_div_mul_comm,
          Real.log_mul (ne_of_gt (div_pos (hposP_init y_init) (hposQ_init y_init)))
            (ne_of_gt (div_pos (hP_pos (Fin.last k) y_last) (hQ_pos (Fin.last k) y_last)))]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [(hP (Fin.last k)).2, mul_one]
      rfl
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hprob_init.2, one_mul, Fin.sum_univ_castSucc]
    have hih := ih (α := α_init) P_init Q_init (fun i => hP i.castSucc)
      (fun i => hP_pos i.castSucc) (fun i => hQ_pos i.castSucc)
    unfold KLd at hih
    rw [hih]
    rfl

theorem nonadaptive_dsubG {k : ℕ} {α : Fin k → Type} [∀ i, Fintype (α i)]
    (P Q : (i : Fin k) → α i → ℝ) (μ τ : Fin k → ℝ)
    (hP : ∀ i, IsProb (P i))
    (hP_pos : ∀ i a, 0 < P i a) (hQ_pos : ∀ i a, 0 < Q i a)
    (hsub : ∀ i, DsubGd (P i) (Q i) (μ i) (τ i)) :
    DsubGd (adaptiveJoint (fun i _ => P i)) (adaptiveJoint (fun i _ => Q i))
      (∑ i : Fin k, μ i) (Real.sqrt (∑ i : Fin k, (τ i) ^ 2)) := by
  have hkl_eq := nonadaptive_kld_eq P Q hP hP_pos hQ_pos
  constructor
  · rw [hkl_eq]
    exact Finset.sum_le_sum (fun i _ => (hsub i).1)
  · intro lam
    have hcent : ∀ y : (i : Fin k) → α i,
        Real.log (adaptiveJoint (fun i _ => P i) y / adaptiveJoint (fun i _ => Q i) y) -
          KLd (adaptiveJoint (fun i _ => P i)) (adaptiveJoint (fun i _ => Q i)) =
        ∑ i : Fin k, (Real.log (P i (y i) / Q i (y i)) - KLd (P i) (Q i)) := by
      intro y
      rw [hkl_eq, Finset.sum_sub_distrib]
      congr 1
      unfold adaptiveJoint
      rw [← Finset.prod_div_distrib, Real.log_prod (fun i _ =>
        ne_of_gt (div_pos (hP_pos i (y i)) (hQ_pos i (y i))))]
    simp_rw [hcent]
    have hmart := adaptive_martingale_mgf (fun i _ => P i)
      (fun i _ a => Real.log (P i a / Q i a) - KLd (P i) (Q i)) τ
      (fun i _ => hP i) (fun i _ l => (hsub i).2 l) lam
    have hsq : Real.sqrt (∑ i : Fin k, (τ i) ^ 2) ^ 2 = ∑ i : Fin k, (τ i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (τ i)))
    rwa [hsq]

def claim_13 : Prop :=
  ∀ (k : ℕ) (μ τ : Fin k → ℝ), (∀ i, 0 ≤ μ i) → (∀ i, 0 ≤ τ i) →
    ∀ (U : Type) [DecidableEq U] (n : ℕ) (α : Fin k → Type) [∀ i, Fintype (α i)]
      (M : (i : Fin k) → (Fin n → U) → α i → ℝ)
      (x_db y_db : (i : Fin k) → (Fin n → U)),
      (∀ i, IsCDPd (M i) (μ i) (τ i)) →
      (∀ i, hammingDist (x_db i) (y_db i) = 1) →
      DsubGd (adaptiveJoint (fun i _ => M i (x_db i)))
        (adaptiveJoint (fun i _ => M i (y_db i)))
        (∑ i : Fin k, μ i) (Real.sqrt (∑ i : Fin k, (τ i) ^ 2))

theorem prove_claim_13 : claim_13 := by
  intro k μ τ _ _ U _ n α _ M x_db y_db hcdp hadj
  exact nonadaptive_dsubG (fun i => M i (x_db i)) (fun i => M i (y_db i)) μ τ
    (fun i => ((hcdp i).1 (x_db i)).1)
    (fun i => ((hcdp i).1 (x_db i)).2)
    (fun i => ((hcdp i).1 (y_db i)).2)
    (fun i => (hcdp i).2 (x_db i) (y_db i) (hadj i))

noncomputable def rrBit (flag b : Bool) : ℝ :=
  if b = flag then Real.exp 3 / (Real.exp 3 + 1) else 1 / (Real.exp 3 + 1)

noncomputable def rrProd16 (flag : Bool) : (Fin 16 → Bool) → ℝ :=
  adaptiveJoint (k := 16) (α := fun _ => Bool) (fun _ _ => rrBit flag)

theorem rrBit_prob (flag : Bool) : IsProb (rrBit flag) ∧ PosSupport (rrBit flag) := by
  have he3_pos : 0 < Real.exp 3 := Real.exp_pos 3
  have hden_pos : 0 < Real.exp 3 + 1 := by linarith
  have hp1_pos : 0 < Real.exp 3 / (Real.exp 3 + 1) := div_pos he3_pos hden_pos
  have hq1_pos : 0 < 1 / (Real.exp 3 + 1) := div_pos zero_lt_one hden_pos
  have hpq1 : Real.exp 3 / (Real.exp 3 + 1) + 1 / (Real.exp 3 + 1) = 1 := by
    rw [← add_div, div_self (ne_of_gt hden_pos)]
  refine ⟨⟨fun b => ?_, ?_⟩, fun b => ?_⟩
  · dsimp only [rrBit]; split_ifs <;> linarith
  · rw [Fintype.sum_bool]
    cases flag <;> simp only [rrBit, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> linarith
  · dsimp only [rrBit]; split_ifs <;> assumption

theorem rrBit_kl (flag : Bool) :
    KLd (rrBit flag) (rrBit (!flag)) = 3 * (Real.exp 3 - 1) / (Real.exp 3 + 1) := by
  have hden_pos : 0 < Real.exp 3 + 1 := by linarith [Real.exp_pos 3]
  have hratio1 : (Real.exp 3 / (Real.exp 3 + 1)) / (1 / (Real.exp 3 + 1)) = Real.exp 3 := by
    rw [div_div_div_cancel_right₀ (ne_of_gt hden_pos), div_one]
  have hratio2 : (1 / (Real.exp 3 + 1)) / (Real.exp 3 / (Real.exp 3 + 1)) = Real.exp (-3) := by
    rw [div_div_div_cancel_right₀ (ne_of_gt hden_pos), one_div, Real.exp_neg]
  unfold KLd
  rw [Fintype.sum_bool]
  cases flag <;>
    simp only [rrBit, Bool.not_true, Bool.not_false, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false] <;>
    rw [hratio1, hratio2, Real.log_exp, Real.log_exp] <;> ring

theorem rrBit_dsubG (flag : Bool) :
    DsubGd (rrBit flag) (rrBit (!flag)) (3 * (Real.exp 3 - 1) / (Real.exp 3 + 1)) 3 := by
  have he3_pos : 0 < Real.exp 3 := Real.exp_pos 3
  have hden_pos : 0 < Real.exp 3 + 1 := by linarith
  have hmax_all : ∀ f : Bool, MaxDivd (rrBit f) (rrBit (!f)) 3 := by
    intro f b
    have h1 : Real.exp 3 / (Real.exp 3 + 1) = Real.exp 3 * (1 / (Real.exp 3 + 1)) := by ring
    have h2 : 1 / (Real.exp 3 + 1) ≤ Real.exp 3 * (Real.exp 3 / (Real.exp 3 + 1)) := by
      have hexp1 : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
      have hq_nn : 0 ≤ 1 / (Real.exp 3 + 1) := by positivity
      calc 1 / (Real.exp 3 + 1) = 1 * (1 * (1 / (Real.exp 3 + 1))) := by ring
        _ ≤ Real.exp 3 * (Real.exp 3 * (1 / (Real.exp 3 + 1))) := by
            have := mul_le_mul_of_nonneg_right hexp1 hq_nn
            exact (mul_le_mul_of_nonneg_right hexp1 (by linarith)).trans
              (mul_le_mul_of_nonneg_left this (Real.exp_nonneg _))
        _ = Real.exp 3 * (Real.exp 3 / (Real.exp 3 + 1)) := by ring
    cases f <;> cases b <;>
      simp only [rrBit, Bool.not_true, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false] <;> linarith
  have hmax1 : MaxDivd (rrBit flag) (rrBit (!flag)) 3 := hmax_all flag
  have hmax2 : MaxDivd (rrBit (!flag)) (rrBit flag) 3 := by simpa using hmax_all (!flag)
  refine ⟨le_of_eq (rrBit_kl flag), ?_⟩
  set μb := KLd (rrBit flag) (rrBit (!flag))
  have hbd : ∀ b : Bool, Real.log (rrBit flag b / rrBit (!flag) b) - μb ∈
      Set.Icc (-3 - μb) (3 - μb) := by
    intro b
    have h1 : Real.log (rrBit flag b / rrBit (!flag) b) ≤ 3 := by
      have hle : rrBit flag b / rrBit (!flag) b ≤ Real.exp 3 :=
        (div_le_iff₀ ((rrBit_prob (!flag)).2 b)).mpr (hmax1 b)
      calc Real.log (rrBit flag b / rrBit (!flag) b) ≤ Real.log (Real.exp 3) :=
            Real.log_le_log (div_pos ((rrBit_prob flag).2 b) ((rrBit_prob (!flag)).2 b)) hle
        _ = 3 := Real.log_exp 3
    have h2 : -3 ≤ Real.log (rrBit flag b / rrBit (!flag) b) := by
      have hle : Real.exp (-3) ≤ rrBit flag b / rrBit (!flag) b := by
        rw [Real.exp_neg, le_div_iff₀ ((rrBit_prob (!flag)).2 b)]
        have h := mul_le_mul_of_nonneg_left (hmax2 b) (inv_nonneg.mpr (le_of_lt he3_pos))
        rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt he3_pos), one_mul] at h
      calc -3 = Real.log (Real.exp (-3)) := (Real.log_exp (-3)).symm
        _ ≤ Real.log (rrBit flag b / rrBit (!flag) b) := Real.log_le_log (Real.exp_pos _) hle
    exact ⟨by linarith, by linarith⟩
  have hmean : ∑ b : Bool, rrBit flag b *
      (Real.log (rrBit flag b / rrBit (!flag) b) - μb) = 0 := by
    have h1 : ∑ b : Bool, rrBit flag b *
        (Real.log (rrBit flag b / rrBit (!flag) b) - μb) =
        (∑ b : Bool, rrBit flag b * Real.log (rrBit flag b / rrBit (!flag) b)) -
        μb * ∑ b : Bool, rrBit flag b := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    rw [h1, (rrBit_prob flag).1.2, mul_one]; unfold μb KLd; ring
  intro lam
  have hh := discrete_hoeffding (rrBit_prob flag).1 hbd hmean lam
  have hhalf : (3 - μb - (-3 - μb)) / 2 = 3 := by ring
  rwa [hhalf] at hh

theorem rrProd16_props (flag : Bool) :
    IsProb (rrProd16 flag) ∧ PosSupport (rrProd16 flag) ∧
    KLd (rrProd16 flag) (rrProd16 (!flag)) = 16 * (3 * (Real.exp 3 - 1) / (Real.exp 3 + 1)) ∧
    DsubGd (rrProd16 flag) (rrProd16 (!flag)) (16 * (3 * (Real.exp 3 - 1) / (Real.exp 3 + 1))) 12 := by
  refine ⟨adaptiveJoint_isProb _ (fun _ _ => (rrBit_prob flag).1),
    fun w => by unfold rrProd16 adaptiveJoint; exact Finset.prod_pos (fun j _ => (rrBit_prob flag).2 (w j)),
    ?_, ?_⟩
  · have h := nonadaptive_kld_eq (k := 16) (α := fun _ => Bool)
      (fun _ => rrBit flag) (fun _ => rrBit (!flag))
      (fun _ => (rrBit_prob flag).1) (fun _ => (rrBit_prob flag).2) (fun _ => (rrBit_prob (!flag)).2)
    change KLd (rrProd16 flag) (rrProd16 (!flag)) = _ at h
    rw [h]
    simp only [rrBit_kl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · have h := nonadaptive_dsubG (k := 16) (α := fun _ => Bool)
      (fun _ => rrBit flag) (fun _ => rrBit (!flag))
      (fun _ => 3 * (Real.exp 3 - 1) / (Real.exp 3 + 1)) (fun _ => 3)
      (fun _ => (rrBit_prob flag).1) (fun _ => (rrBit_prob flag).2) (fun _ => (rrBit_prob (!flag)).2)
      (fun _ => rrBit_dsubG flag)
    have hsum_μ : ∑ _i : Fin 16, (3 * (Real.exp 3 - 1) / (Real.exp 3 + 1)) =
        16 * (3 * (Real.exp 3 - 1) / (Real.exp 3 + 1)) := by simp
    have hsum_τ : Real.sqrt (∑ _i : Fin 16, (3 : ℝ) ^ 2) = 12 := by
      have h1 : ∑ _i : Fin 16, (3 : ℝ) ^ 2 = 12 ^ 2 := by norm_num
      rw [h1, Real.sqrt_sq (by norm_num)]
    rw [hsum_μ, hsum_τ] at h
    exact h

theorem self_dsubGd {β : Type} [Fintype β] {p : β → ℝ} {m t : ℝ}
    (hp : IsProb p) (hpos : PosSupport p) (hm : 0 ≤ m) : DsubGd p p m t := by
  have hkl : KLd p p = 0 := by
    unfold KLd
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [div_self (ne_of_gt (hpos a)), Real.log_one, mul_zero]
  refine ⟨by linarith, fun lam => ?_⟩
  rw [hkl]
  have hsum : ∑ a : β, p a * Real.exp (lam * (Real.log (p a / p a) - 0)) = 1 := by
    have : ∀ a : β, p a * Real.exp (lam * (Real.log (p a / p a) - 0)) = p a := by
      intro a; rw [div_self (ne_of_gt (hpos a)), Real.log_one]; simp
    simp_rw [this]; exact hp.2
  rw [hsum]
  exact Real.one_le_exp (by positivity)

abbrev cdpCounterAlpha : Fin 2 → Type
  | ⟨0, _⟩ => Bool
  | ⟨_ + 1, _⟩ => Fin 16 → Bool

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  set μ1 : ℝ := 16 * (3 * (Real.exp 3 - 1) / (Real.exp 3 + 1)) with hμ1_def
  have hden_pos : 0 < Real.exp 3 + 1 := by linarith [Real.exp_pos 3]
  have hμ1_nn : 0 ≤ μ1 := by
    have : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    rw [hμ1_def]; positivity
  let unifB : Bool → ℝ := fun _ => 1 / 2
  have hunif_prob : IsProb unifB ∧ PosSupport unifB := by
    refine ⟨⟨fun _ => by norm_num, ?_⟩, fun _ => by norm_num⟩
    rw [Fintype.sum_bool]; norm_num [unifB]
  let M0 : (Fin 1 → Fin 3) → Bool → ℝ := fun _ => unifB
  let M1 : (Fin 1 → Fin 3) → (Fin 16 → Bool) → ℝ := fun d => rrProd16 (decide (d 0 = 0))
  have hM0_cdp : IsCDPd M0 0 0 :=
    ⟨fun _ => hunif_prob, fun _ _ _ => self_dsubGd hunif_prob.1 hunif_prob.2 le_rfl⟩
  have hM1_cdp : IsCDPd M1 μ1 12 := by
    refine ⟨fun d => ⟨(rrProd16_props _).1, (rrProd16_props _).2.1⟩, fun d d' _ => ?_⟩
    by_cases hEq : decide (d 0 = 0) = decide (d' 0 = 0)
    · dsimp only [M1]; rw [hEq]
      exact self_dsubGd (rrProd16_props _).1 (rrProd16_props _).2.1 hμ1_nn
    · dsimp only [M1]
      have hnot : decide (d' 0 = 0) = !decide (d 0 = 0) := by
        cases h1 : decide (d 0 = 0) <;> cases h2 : decide (d' 0 = 0) <;> simp_all
      rw [hnot]
      exact (rrProd16_props (decide (d 0 = 0))).2.2.2
  let instF : ∀ i : Fin 2, Fintype (cdpCounterAlpha i) := fun i =>
    match i with
    | ⟨0, _⟩ => inferInstance
    | ⟨_ + 1, _⟩ => inferInstance
  let μ : Fin 2 → ℝ := fun i => if i = 0 then 0 else μ1
  let τ : Fin 2 → ℝ := fun i => if i = 0 then 0 else 12
  let M_game : (i : Fin 2) → ((j : Fin i.1) → cdpCounterAlpha ⟨j.1, Nat.lt_trans j.2 i.2⟩) →
      (Fin 1 → Fin 3) → cdpCounterAlpha i → ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => fun _ => M0
    | ⟨_ + 1, _⟩ => fun _ => M1
  let x_game : (i : Fin 2) → ((j : Fin i.1) → cdpCounterAlpha ⟨j.1, Nat.lt_trans j.2 i.2⟩) →
      (Fin 1 → Fin 3) := fun i =>
    match i with
    | ⟨0, _⟩ => fun _ _ => 0
    | ⟨_ + 1, _⟩ => fun h => if h ⟨0, Nat.zero_lt_succ _⟩ = true then (fun _ => 0) else (fun _ => 1)
  let y_game : (i : Fin 2) → ((j : Fin i.1) → cdpCounterAlpha ⟨j.1, Nat.lt_trans j.2 i.2⟩) →
      (Fin 1 → Fin 3) := fun i =>
    match i with
    | ⟨0, _⟩ => fun _ _ => 1
    | ⟨_ + 1, _⟩ => fun h => if h ⟨0, Nat.zero_lt_succ _⟩ = true then (fun _ => 1) else (fun _ => 2)
  have hM_cdp : ∀ i h, IsCDPd (M_game i h) (μ i) (τ i) := by
    intro i
    match i with
    | ⟨0, _⟩ => intro _; exact hM0_cdp
    | ⟨1, _⟩ => intro _; exact hM1_cdp
  have hxy_adj : ∀ i h, hammingDist (x_game i h) (y_game i h) = 1 := by
    intro i
    match i with
    | ⟨0, _⟩ =>
      intro _
      exact (by decide : hammingDist (fun _ : Fin 1 => (0 : Fin 3)) (fun _ => 1) = 1)
    | ⟨1, _⟩ =>
      intro h
      dsimp only [x_game, y_game]
      cases h ⟨0, Nat.zero_lt_succ 0⟩
      · exact (by decide : hammingDist (fun _ : Fin 1 => (1 : Fin 3)) (fun _ => 2) = 1)
      · exact (by decide : hammingDist (fun _ : Fin 1 => (0 : Fin 3)) (fun _ => 1) = 1)
  have hmain := h 2 μ τ
    (fun i => by fin_cases i <;> simp [μ, hμ1_nn])
    (fun i => by fin_cases i <;> norm_num [τ])
    (Fin 3) 1 cdpCounterAlpha M_game x_game y_game hM_cdp hxy_adj
  set Uj := adaptiveJoint (fun i h => M_game i h (x_game i h))
  set Vj := adaptiveJoint (fun i h => M_game i h (y_game i h))
  have hUj_prob : IsProb Uj :=
    adaptiveJoint_isProb _ (fun i h => ((hM_cdp i h).1 (x_game i h)).1)
  have hsum_τ2 : Real.sqrt (∑ i : Fin 2, (τ i) ^ 2) = 12 := by
    rw [Fin.sum_univ_two]
    have h1 : (τ 0) ^ 2 + (τ 1) ^ 2 = 12 ^ 2 := by norm_num [τ]
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hvar_le : ∑ y : (i : Fin 2) → cdpCounterAlpha i,
      Uj y * (Real.log (Uj y / Vj y) - KLd Uj Vj) ^ 2 ≤ 144 := by
    have h1 := discrete_sum_sq_le_of_subG hUj_prob hmain.2
    rw [hsum_τ2] at h1
    linarith
  let mk2 : Bool × (Fin 16 → Bool) → ((i : Fin 2) → cdpCounterAlpha i) := fun p i =>
    match i with
    | ⟨0, _⟩ => p.1
    | ⟨_ + 1, _⟩ => p.2
  let e2 : Bool × (Fin 16 → Bool) ≃ ((i : Fin 2) → cdpCounterAlpha i) :=
    { toFun := mk2
      invFun := fun y => (y 0, y 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun y => by
        ext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl }
  have hUj_mk : ∀ (b : Bool) (w : Fin 16 → Bool),
      Uj (mk2 (b, w)) = (1 / 2 : ℝ) * (if b then rrProd16 true w else rrProd16 false w) := by
    intro b w
    change ∏ i : Fin 2, M_game i (prefixOf i (mk2 (b, w))) (x_game i (prefixOf i (mk2 (b, w)))) (mk2 (b, w) i) = _
    rw [Fin.prod_univ_two]
    dsimp only [M_game, x_game, mk2, prefixOf, M0, M1, unifB]
    cases b <;> rfl
  have hVj_mk : ∀ (b : Bool) (w : Fin 16 → Bool),
      Vj (mk2 (b, w)) = (1 / 2 : ℝ) * rrProd16 false w := by
    intro b w
    change ∏ i : Fin 2, M_game i (prefixOf i (mk2 (b, w))) (y_game i (prefixOf i (mk2 (b, w)))) (mk2 (b, w) i) = _
    rw [Fin.prod_univ_two]
    dsimp only [M_game, y_game, mk2, prefixOf, M0, M1, unifB]
    cases b <;> rfl
  have hkl_val : KLd Uj Vj = μ1 / 2 := by
    unfold KLd
    rw [← Fintype.sum_equiv e2 (fun p => Uj (e2 p) * Real.log (Uj (e2 p) / Vj (e2 p)))
      (fun y => Uj y * Real.log (Uj y / Vj y)) (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool]
    have hT : ∑ w : Fin 16 → Bool,
        Uj (mk2 (true, w)) * Real.log (Uj (mk2 (true, w)) / Vj (mk2 (true, w))) = (1 / 2) * μ1 := by
      have hterm : ∀ w : Fin 16 → Bool,
          Uj (mk2 (true, w)) * Real.log (Uj (mk2 (true, w)) / Vj (mk2 (true, w))) =
          (1 / 2 : ℝ) * (rrProd16 true w * Real.log (rrProd16 true w / rrProd16 false w)) := by
        intro w
        rw [hUj_mk true w, hVj_mk true w]
        simp only [↓reduceIte]
        rw [mul_div_mul_left _ _ (by norm_num)]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hkl_t : ∑ w : Fin 16 → Bool,
          rrProd16 true w * Real.log (rrProd16 true w / rrProd16 false w) = μ1 :=
        (rrProd16_props true).2.2.1
      rw [hkl_t]
    have hF : ∑ w : Fin 16 → Bool,
        Uj (mk2 (false, w)) * Real.log (Uj (mk2 (false, w)) / Vj (mk2 (false, w))) = 0 := by
      refine Finset.sum_eq_zero (fun w _ => ?_)
      rw [hUj_mk false w, hVj_mk false w]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : (1 / 2 : ℝ) * rrProd16 false w ≠ 0 :=
        mul_ne_zero (by norm_num) (ne_of_gt ((rrProd16_props false).2.1 w))
      rw [div_self hne, Real.log_one, mul_zero]
    change (∑ w, Uj (mk2 (true, w)) * Real.log (Uj (mk2 (true, w)) / Vj (mk2 (true, w)))) +
      (∑ w, Uj (mk2 (false, w)) * Real.log (Uj (mk2 (false, w)) / Vj (mk2 (false, w)))) = μ1 / 2
    rw [hT, hF]; ring
  have hvar_lb : μ1 ^ 2 / 8 ≤
      ∑ y : (i : Fin 2) → cdpCounterAlpha i, Uj y * (Real.log (Uj y / Vj y) - KLd Uj Vj) ^ 2 := by
    rw [← Fintype.sum_equiv e2
      (fun p => Uj (e2 p) * (Real.log (Uj (e2 p) / Vj (e2 p)) - KLd Uj Vj) ^ 2)
      (fun y => Uj y * (Real.log (Uj y / Vj y) - KLd Uj Vj) ^ 2) (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool]
    have hT_nn : 0 ≤ ∑ w : Fin 16 → Bool,
        Uj (mk2 (true, w)) * (Real.log (Uj (mk2 (true, w)) / Vj (mk2 (true, w))) - KLd Uj Vj) ^ 2 :=
      Finset.sum_nonneg (fun w _ => mul_nonneg (hUj_prob.1 _) (sq_nonneg _))
    have hF_eq : ∑ w : Fin 16 → Bool,
        Uj (mk2 (false, w)) * (Real.log (Uj (mk2 (false, w)) / Vj (mk2 (false, w))) - KLd Uj Vj) ^ 2 =
        μ1 ^ 2 / 8 := by
      have hterm : ∀ w : Fin 16 → Bool,
          Uj (mk2 (false, w)) *
            (Real.log (Uj (mk2 (false, w)) / Vj (mk2 (false, w))) - KLd Uj Vj) ^ 2 =
          ((1 / 2 : ℝ) * (μ1 ^ 2 / 4)) * rrProd16 false w := by
        intro w
        rw [hUj_mk false w, hVj_mk false w]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : (1 / 2 : ℝ) * rrProd16 false w ≠ 0 :=
          mul_ne_zero (by norm_num) (ne_of_gt ((rrProd16_props false).2.1 w))
        rw [div_self hne, Real.log_one, hkl_val]
        ring
      simp_rw [hterm, ← Finset.mul_sum, (rrProd16_props false).1.2, mul_one]
      ring
    change μ1 ^ 2 / 8 ≤
      (∑ w, Uj (mk2 (true, w)) * (Real.log (Uj (mk2 (true, w)) / Vj (mk2 (true, w))) - KLd Uj Vj) ^ 2) +
      (∑ w, Uj (mk2 (false, w)) * (Real.log (Uj (mk2 (false, w)) / Vj (mk2 (false, w))) - KLd Uj Vj) ^ 2)
    linarith
  have he3_gt : (19 : ℝ) < Real.exp 3 := by
    have he1 := Real.exp_one_gt_d9
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h3]
    clear h hmain hvar_le hvar_lb hkl_val hUj_mk hVj_mk hUj_prob hM0_cdp hM1_cdp hM_cdp hxy_adj
    nlinarith
  have hμ1_gt : (43 : ℝ) < μ1 := by
    rw [hμ1_def]
    have : 43 * (Real.exp 3 + 1) < 16 * (3 * (Real.exp 3 - 1)) := by linarith
    have hdiv := (lt_div_iff₀ hden_pos).mpr this
    have hrw : 16 * (3 * (Real.exp 3 - 1)) / (Real.exp 3 + 1) =
        16 * (3 * (Real.exp 3 - 1) / (Real.exp 3 + 1)) := by ring
    linarith
  clear h hmain hkl_val hUj_mk hVj_mk hUj_prob hM0_cdp hM1_cdp hM_cdp hxy_adj
  nlinarith


-- ============================================================
-- Section 4: Group Privacy (Lemma 4.2, Lemma 4.3, Claims 4.4-4.5, Fact 4.6)
-- ============================================================

theorem dsubGd_kld_le_half_sq {α : Type} [Fintype α] {p q : α → ℝ} {μ τ : ℝ}
    (_hp : IsProb p) (hq : IsProb q) (hp_pos : PosSupport p) (hq_pos : PosSupport q)
    (hsub : DsubGd p q μ τ) :
    KLd p q ≤ τ ^ 2 / 2 := by
  have hmgf := hsub.2 (-1)
  have hsum : ∑ a, p a * Real.exp ((-1 : ℝ) * (Real.log (p a / q a) - KLd p q)) =
      Real.exp (KLd p q) := by
    have hterm : ∀ a, p a * Real.exp ((-1 : ℝ) * (Real.log (p a / q a) - KLd p q)) =
        Real.exp (KLd p q) * q a := by
      intro a
      have hrw : (-1 : ℝ) * (Real.log (p a / q a) - KLd p q) =
          KLd p q + (-Real.log (p a / q a)) := by ring
      rw [hrw, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos (hp_pos a) (hq_pos a))]
      have hpa : p a ≠ 0 := ne_of_gt (hp_pos a)
      have hqa : q a ≠ 0 := ne_of_gt (hq_pos a)
      field_simp
    simp_rw [hterm, ← Finset.mul_sum, hq.2, mul_one]
  rw [hsum] at hmgf
  have hle := Real.exp_le_exp.mp hmgf
  linarith

theorem discrete_cauchy_schwarz {α : Type} [Fintype α] {p : α → ℝ} (hp : IsProb p)
    (f g : α → ℝ) :
    ∑ a, p a * (f a * g a) ≤
      Real.sqrt (∑ a, p a * f a ^ 2) * Real.sqrt (∑ a, p a * g a ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => Real.sqrt (p a) * f a) (fun a => Real.sqrt (p a) * g a)
  have hl : ∑ a, (Real.sqrt (p a) * f a) * (Real.sqrt (p a) * g a) = ∑ a, p a * (f a * g a) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hmul : (Real.sqrt (p a) * f a) * (Real.sqrt (p a) * g a) =
        (Real.sqrt (p a) * Real.sqrt (p a)) * (f a * g a) := by ring
    rw [hmul, Real.mul_self_sqrt (hp.1 a)]
  have hr1 : ∑ a, (Real.sqrt (p a) * f a) ^ 2 = ∑ a, p a * f a ^ 2 := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [mul_pow, Real.sq_sqrt (hp.1 a)]
  have hr2 : ∑ a, (Real.sqrt (p a) * g a) ^ 2 = ∑ a, p a * g a ^ 2 := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [mul_pow, Real.sq_sqrt (hp.1 a)]
  rw [hl, hr1, hr2] at hcs
  have hnn1 : 0 ≤ ∑ a, p a * f a ^ 2 :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hp.1 a) (sq_nonneg _))
  have hnn2 : 0 ≤ ∑ a, p a * g a ^ 2 :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hp.1 a) (sq_nonneg _))
  have hsq : (∑ a, p a * (f a * g a)) ^ 2 ≤
      (Real.sqrt (∑ a, p a * f a ^ 2) * Real.sqrt (∑ a, p a * g a ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
    exact hcs
  have hnn : 0 ≤ Real.sqrt (∑ a, p a * f a ^ 2) * Real.sqrt (∑ a, p a * g a ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

theorem discrete_log_ratio_sq_le {α : Type} [Fintype α] {p q : α → ℝ} {μ τ : ℝ}
    (hp : IsProb p) (hsub : DsubGd p q μ τ) :
    ∑ a, p a * (Real.log (p a / q a)) ^ 2 ≤ τ ^ 2 + (KLd p q) ^ 2 := by
  set S : α → ℝ := fun a => Real.log (p a / q a) - KLd p q
  have hS_mean : ∑ a, p a * S a = 0 := by
    have h1 : ∀ a, p a * S a = p a * Real.log (p a / q a) - KLd p q * p a := by
      intro a; dsimp only [S]; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, mul_one]
    exact sub_self (KLd p q)
  have hS_sq : ∑ a, p a * (S a) ^ 2 ≤ τ ^ 2 := discrete_sum_sq_le_of_subG hp hsub.2
  have hexp : ∑ a, p a * (Real.log (p a / q a)) ^ 2 =
      (∑ a, p a * (S a) ^ 2) + 2 * KLd p q * (∑ a, p a * S a) +
        (KLd p q) ^ 2 * (∑ a, p a) := by
    have hpt : ∀ a, p a * (Real.log (p a / q a)) ^ 2 =
        p a * (S a) ^ 2 + (2 * KLd p q) * (p a * S a) + (KLd p q) ^ 2 * p a := by
      intro a; dsimp only [S]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hS_mean, hp.2]
  linarith

theorem discrete_change_of_measure {α : Type} [Fintype α] {D D' : α → ℝ}
    (hD_pos : PosSupport D) (hD'_pos : PosSupport D') (f : α → ℝ) :
    ∑ x, D x * f x =
      Real.exp (-KLd D' D) *
        ∑ x, D' x * (f x * Real.exp (-(Real.log (D' x / D x) - KLd D' D))) := by
  have hterm : ∀ x, D' x * (f x * Real.exp (-(Real.log (D' x / D x) - KLd D' D))) =
      Real.exp (KLd D' D) * (D x * f x) := by
    intro x
    have hrw : -(Real.log (D' x / D x) - KLd D' D) =
        KLd D' D + (-Real.log (D' x / D x)) := by ring
    rw [hrw, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos (hD'_pos x) (hD_pos x))]
    have hDx : D x ≠ 0 := ne_of_gt (hD_pos x)
    have hD'x : D' x ≠ 0 := ne_of_gt (hD'_pos x)
    field_simp
  simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc, ← Real.exp_add]
  simp

theorem rpow_three_halves {τ : ℝ} (hτ : 0 ≤ τ) :
    τ ^ ((3 : ℝ) / 2) = τ * Real.sqrt τ := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · simp
  · rw [Real.sqrt_eq_rpow]
    have h1 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [h1, Real.rpow_add hpos, Real.rpow_one]

theorem rpow_five_halves {τ : ℝ} (hτ : 0 ≤ τ) :
    τ ^ ((5 : ℝ) / 2) = τ ^ 2 * Real.sqrt τ := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · simp
  · rw [Real.sqrt_eq_rpow]
    have h1 : (5 : ℝ) / 2 = 2 + 1 / 2 := by norm_num
    rw [h1, Real.rpow_add hpos, Real.rpow_two]

theorem sqrt_add_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith⟩

theorem pow_four_add_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have hid : 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
      (a - b) ^ 2 * (5 * (a + b) ^ 2 + 2 * a ^ 2 + 2 * b ^ 2) := by ring
  have h1 : 0 ≤ 5 * (a + b) ^ 2 + 2 * a ^ 2 + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  have h2 : 0 ≤ (a - b) ^ 2 * (5 * (a + b) ^ 2 + 2 * a ^ 2 + 2 * b ^ 2) :=
    mul_nonneg (sq_nonneg _) h1
  linarith

theorem pow_six_add_three_le (a b c : ℝ) :
    (a + b + c) ^ 6 ≤ 243 * (a ^ 6 + b ^ 6 + c ^ 6) := by
  have h2 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h3 : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w →
      (u + v + w) ^ 3 ≤ 9 * (u ^ 3 + v ^ 3 + w ^ 3) := by
    intro u v w hu hv hw
    have hid : 9 * (u ^ 3 + v ^ 3 + w ^ 3) - (u + v + w) ^ 3 =
        (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) +
          3 * (u + v) * (u - v) ^ 2 + 3 * (v + w) * (v - w) ^ 2 +
          3 * (w + u) * (w - u) ^ 2 := by ring
    have hnn1 : 0 ≤ (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    have hnn2 : 0 ≤ 3 * (u + v) * (u - v) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hnn3 : 0 ≤ 3 * (v + w) * (v - w) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hnn4 : 0 ≤ 3 * (w + u) * (w - u) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hcube : ((a + b + c) ^ 2) ^ 3 ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 3 :=
    pow_le_pow_left₀ (sq_nonneg _) h2 3
  have h3abc := h3 (a ^ 2) (b ^ 2) (c ^ 2) (sq_nonneg a) (sq_nonneg b) (sq_nonneg c)
  have hpow1 : ((a + b + c) ^ 2) ^ 3 = (a + b + c) ^ 6 := by ring
  have hpow2 : (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 3 = 27 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 := by ring
  have hpow3 : (a ^ 2) ^ 3 + (b ^ 2) ^ 3 + (c ^ 2) ^ 3 = a ^ 6 + b ^ 6 + c ^ 6 := by ring
  rw [hpow1, hpow2] at hcube
  rw [hpow3] at h3abc
  linarith

/-- Claim 23 (Lemma 4.2): Expected privacy loss for a two-step chain (group privacy). -/
def claim_23 : Prop :=
  ∀ {α : Type} [Fintype α] (D D' D'' : α → ℝ) (μ₁ τ₁ μ₂ τ₂ : ℝ),
    IsProb D → IsProb D' → IsProb D'' →
    PosSupport D → PosSupport D' → PosSupport D'' →
    0 ≤ τ₁ → 0 ≤ τ₂ → τ₁ ≤ 1 / 3 →
    DsubGd D D' μ₁ τ₁ → DsubGd D' D μ₁ τ₁ →
    DsubGd D' D'' μ₂ τ₂ → DsubGd D'' D' μ₂ τ₂ →
    KLd D D'' ≤ μ₁ + μ₂ + τ₁ * τ₂ + ((2 * τ₁ ^ 2 * τ₂) + ((τ₁ + 3 * τ₁ ^ 2) * μ₂))

theorem prove_claim_23 : claim_23 := by
  intro α _ D D' D'' μ₁ τ₁ μ₂ τ₂ hD hD' hD'' hD_pos hD'_pos hD''_pos
    hτ₁0 hτ₂0 hτ₁3 hDD' hD'D hD'D'' _hD''D'
  have hkl1_nn : 0 ≤ KLd D D' := kld_nonneg hD hD' hD_pos hD'_pos
  have hkl1'_nn : 0 ≤ KLd D' D := kld_nonneg hD' hD hD'_pos hD_pos
  have hkl2_nn : 0 ≤ KLd D' D'' := kld_nonneg hD' hD'' hD'_pos hD''_pos
  have hμ₂_nn : 0 ≤ μ₂ := le_trans hkl2_nn hD'D''.1
  have hsplit : KLd D D'' = KLd D D' + ∑ x, D x * Real.log (D' x / D'' x) := by
    unfold KLd
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hlog : Real.log (D x / D'' x) = Real.log (D x / D' x) + Real.log (D' x / D'' x) := by
      rw [← Real.log_mul (ne_of_gt (div_pos (hD_pos x) (hD'_pos x)))
        (ne_of_gt (div_pos (hD'_pos x) (hD''_pos x)))]
      congr 1
      have hne : D' x ≠ 0 := ne_of_gt (hD'_pos x)
      field_simp
    rw [hlog, mul_add]
  rw [hsplit]
  set A : ℝ := ∑ x, D' x *
    (Real.log (D' x / D'' x) * Real.exp (-(Real.log (D' x / D x) - KLd D' D)))
  have hch : ∑ x, D x * Real.log (D' x / D'' x) = Real.exp (-KLd D' D) * A :=
    discrete_change_of_measure hD_pos hD'_pos (fun x => Real.log (D' x / D'' x))
  have hsecond : ∑ x, D x * Real.log (D' x / D'' x) ≤
      μ₂ + τ₁ * τ₂ + ((2 * τ₁ ^ 2 * τ₂) + ((τ₁ + 3 * τ₁ ^ 2) * μ₂)) := by
    rw [hch]
    by_cases hA : 0 ≤ A
    · have hexp_le : Real.exp (-KLd D' D) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hstep1 : Real.exp (-KLd D' D) * A ≤ A := by nlinarith
      have hY_mgf : ∀ lam : ℝ,
          ∑ x, D' x * Real.exp (lam * (-(Real.log (D' x / D x) - KLd D' D))) ≤
            Real.exp (lam ^ 2 * τ₁ ^ 2 / 2) := by
        intro lam
        have h := hD'D.2 (-lam)
        have harg1 : ∀ x, lam * (-(Real.log (D' x / D x) - KLd D' D)) =
            (-lam) * (Real.log (D' x / D x) - KLd D' D) := fun x => by ring
        have harg2 : (-lam) ^ 2 * τ₁ ^ 2 / 2 = lam ^ 2 * τ₁ ^ 2 / 2 := by ring
        simp_rw [harg1]
        rwa [harg2] at h
      have hsharp := discrete_expected_exp_sharp hD' hτ₁0 hτ₁3 hY_mgf
        (X := fun x => Real.log (D' x / D'' x))
      have hsq : ∑ x, D' x * (Real.log (D' x / D'' x)) ^ 2 ≤ τ₂ ^ 2 + (KLd D' D'') ^ 2 :=
        discrete_log_ratio_sq_le hD' hD'D''
      have hsqrt_le : Real.sqrt (∑ x, D' x * (Real.log (D' x / D'' x)) ^ 2) ≤ τ₂ + μ₂ := by
        calc Real.sqrt (∑ x, D' x * (Real.log (D' x / D'' x)) ^ 2)
            ≤ Real.sqrt (τ₂ ^ 2 + (KLd D' D'') ^ 2) := Real.sqrt_le_sqrt hsq
          _ ≤ τ₂ + KLd D' D'' := sqrt_add_sq_le hτ₂0 hkl2_nn
          _ ≤ τ₂ + μ₂ := by linarith [hD'D''.1]
      have hfac_nn : 0 ≤ τ₁ + 2 * τ₁ ^ 2 := by positivity
      have hA_le : A ≤ KLd D' D'' + (τ₂ + μ₂) * (τ₁ + 2 * τ₁ ^ 2) := by
        have hm := mul_le_mul_of_nonneg_right hsqrt_le hfac_nn
        change A ≤ KLd D' D'' + Real.sqrt (∑ x, D' x * (Real.log (D' x / D'' x)) ^ 2) *
          (τ₁ + 2 * τ₁ ^ 2) at hsharp
        linarith
      have hkl2_le : KLd D' D'' ≤ μ₂ := hD'D''.1
      nlinarith [sq_nonneg τ₁]
    · push Not at hA
      have hneg : Real.exp (-KLd D' D) * A ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (le_of_lt hA)
      have hrhs_nn : 0 ≤ μ₂ + τ₁ * τ₂ + ((2 * τ₁ ^ 2 * τ₂) + ((τ₁ + 3 * τ₁ ^ 2) * μ₂)) := by
        positivity
      linarith
  linarith [hDD'.1]

/-- Claim 25 (Claim 4.4): Second-moment bound for the two-step privacy loss in Case II. -/
def claim_25 : Prop :=
  ∀ {α : Type} [Fintype α] (D D' D'' : α → ℝ) (μ₁ τ₁ μ₂ τ₂ τ : ℝ),
    IsProb D → IsProb D' → IsProb D'' →
    PosSupport D → PosSupport D' → PosSupport D'' →
    0 ≤ τ₁ → 0 ≤ τ₂ → τ₁ ≤ τ → τ₂ ≤ τ → τ ≤ 1 / 4 →
    μ₁ ≤ τ ^ 2 / 2 → μ₂ ≤ τ ^ 2 / 2 →
    DsubGd D D' μ₁ τ₁ → DsubGd D' D μ₁ τ₁ →
    DsubGd D' D'' μ₂ τ₂ → DsubGd D'' D' μ₂ τ₂ →
    (∑ x, D x * (Real.log (D x / D'' x)) ^ 2) ≤
        2 * (τ₁ ^ 2 + τ₂ ^ 2) + 2 * μ₁ ^ 2 + 2 * μ₂ ^ 2 + 50 * τ₁ * τ₂ ^ 2 ∧
      2 * (τ₁ ^ 2 + τ₂ ^ 2) + 2 * μ₁ ^ 2 + 2 * μ₂ ^ 2 + 50 * τ₁ * τ₂ ^ 2 ≤
        4 * τ ^ 2 + 51 * τ ^ 3 ∧
      4 * τ ^ 2 + 51 * τ ^ 3 ≤ 4 * τ ^ 2 + 26 * τ ^ ((5 : ℝ) / 2)

theorem prove_claim_25 : claim_25 := by
  intro α _ D D' D'' μ₁ τ₁ μ₂ τ₂ τ hD hD' hD'' hD_pos hD'_pos hD''_pos
    hτ₁0 hτ₂0 hτ₁τ hτ₂τ hτ4 hμ₁ hμ₂ hDD' hD'D hD'D'' _hD''D'
  have hτ0 : 0 ≤ τ := le_trans hτ₁0 hτ₁τ
  have hkl1_nn : 0 ≤ KLd D D' := kld_nonneg hD hD' hD_pos hD'_pos
  have hkl1'_nn : 0 ≤ KLd D' D := kld_nonneg hD' hD hD'_pos hD_pos
  have hkl2_nn : 0 ≤ KLd D' D'' := kld_nonneg hD' hD'' hD'_pos hD''_pos
  have hμ₁_nn : 0 ≤ μ₁ := le_trans hkl1_nn hDD'.1
  have hμ₂_nn : 0 ≤ μ₂ := le_trans hkl2_nn hD'D''.1
  have hkl2_half : KLd D' D'' ≤ τ₂ ^ 2 / 2 :=
    dsubGd_kld_le_half_sq hD' hD'' hD'_pos hD''_pos hD'D''
  have hpart1 : ∑ x, D x * (Real.log (D x / D'' x)) ^ 2 ≤
      2 * (τ₁ ^ 2 + τ₂ ^ 2) + 2 * μ₁ ^ 2 + 2 * μ₂ ^ 2 + 50 * τ₁ * τ₂ ^ 2 := by
    have htri : ∑ x, D x * (Real.log (D x / D'' x)) ^ 2 ≤
        2 * (∑ x, D x * (Real.log (D x / D' x)) ^ 2) +
          2 * (∑ x, D x * (Real.log (D' x / D'' x)) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun x _ => ?_)
      have hlog : Real.log (D x / D'' x) = Real.log (D x / D' x) + Real.log (D' x / D'' x) := by
        rw [← Real.log_mul (ne_of_gt (div_pos (hD_pos x) (hD'_pos x)))
          (ne_of_gt (div_pos (hD'_pos x) (hD''_pos x)))]
        congr 1
        have hne : D' x ≠ 0 := ne_of_gt (hD'_pos x)
        field_simp
      rw [hlog]
      have hDx : 0 ≤ D x := hD.1 x
      nlinarith [sq_nonneg (Real.log (D x / D' x) - Real.log (D' x / D'' x))]
    have hterm1 : ∑ x, D x * (Real.log (D x / D' x)) ^ 2 ≤ τ₁ ^ 2 + μ₁ ^ 2 := by
      have h1 := discrete_log_ratio_sq_le hD hDD'
      nlinarith [hDD'.1]
    have hterm2 : ∑ x, D x * (Real.log (D' x / D'' x)) ^ 2 ≤
        τ₂ ^ 2 + μ₂ ^ 2 + 25 * τ₁ * τ₂ ^ 2 := by
      have hch := discrete_change_of_measure hD_pos hD'_pos
        (fun x => (Real.log (D' x / D'' x)) ^ 2)
      rw [hch]
      have hsum_nn : 0 ≤ ∑ x, D' x *
          ((Real.log (D' x / D'' x)) ^ 2 *
            Real.exp (-(Real.log (D' x / D x) - KLd D' D))) :=
        Finset.sum_nonneg (fun x _ => mul_nonneg (hD'.1 x)
          (mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _))))
      have hexp_le : Real.exp (-KLd D' D) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hdrop : Real.exp (-KLd D' D) *
          (∑ x, D' x * ((Real.log (D' x / D'' x)) ^ 2 *
            Real.exp (-(Real.log (D' x / D x) - KLd D' D)))) ≤
          ∑ x, D' x * ((Real.log (D' x / D'' x)) ^ 2 *
            Real.exp (-(Real.log (D' x / D x) - KLd D' D))) := by nlinarith
      have hY_mgf : ∀ lam : ℝ,
          ∑ x, D' x * Real.exp (lam * (-(Real.log (D' x / D x) - KLd D' D))) ≤
            Real.exp (lam ^ 2 * τ₁ ^ 2 / 2) := by
        intro lam
        have h := hD'D.2 (-lam)
        have harg1 : ∀ x, lam * (-(Real.log (D' x / D x) - KLd D' D)) =
            (-lam) * (Real.log (D' x / D x) - KLd D' D) := fun x => by ring
        have harg2 : (-lam) ^ 2 * τ₁ ^ 2 / 2 = lam ^ 2 * τ₁ ^ 2 / 2 := by ring
        simp_rw [harg1]
        rwa [harg2] at h
      have hsharp := discrete_expected_exp_sharp hD' hτ₁0 (by linarith : τ₁ ≤ 1 / 3) hY_mgf
        (X := fun x => (Real.log (D' x / D'' x)) ^ 2)
      have hsq2 : ∑ x, D' x * (Real.log (D' x / D'' x)) ^ 2 ≤ τ₂ ^ 2 + μ₂ ^ 2 := by
        have h1 := discrete_log_ratio_sq_le hD' hD'D''
        nlinarith [hD'D''.1]
      have hmom4 : ∑ x, D' x * ((Real.log (D' x / D'' x)) ^ 2) ^ 2 ≤ (12 * τ₂ ^ 2) ^ 2 := by
        set S'' : α → ℝ := fun x => Real.log (D' x / D'' x) - KLd D' D''
        have h4step : ∑ x, D' x * ((Real.log (D' x / D'' x)) ^ 2) ^ 2 ≤
            8 * (∑ x, D' x * |S'' x| ^ 4) + 8 * (KLd D' D'') ^ 4 := by
          have hpt : ∀ x, D' x * ((Real.log (D' x / D'' x)) ^ 2) ^ 2 ≤
              8 * (D' x * |S'' x| ^ 4) + 8 * (KLd D' D'') ^ 4 * D' x := by
            intro x
            have h1 : ((Real.log (D' x / D'' x)) ^ 2) ^ 2 = (S'' x + KLd D' D'') ^ 4 := by
              dsimp only [S'']; ring
            have h2 := pow_four_add_le (S'' x) (KLd D' D'')
            have h3 : (S'' x) ^ 4 = |S'' x| ^ 4 := by
              have : ((S'' x) ^ 2) ^ 2 = (|S'' x| ^ 2) ^ 2 := by rw [sq_abs]
              linarith
            rw [h1]
            have hD'x := hD'.1 x
            nlinarith
          calc ∑ x, D' x * ((Real.log (D' x / D'' x)) ^ 2) ^ 2
              ≤ ∑ x, (8 * (D' x * |S'' x| ^ 4) + 8 * (KLd D' D'') ^ 4 * D' x) :=
                Finset.sum_le_sum (fun x _ => hpt x)
            _ = 8 * (∑ x, D' x * |S'' x| ^ 4) + 8 * (KLd D' D'') ^ 4 * (∑ x, D' x) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ = 8 * (∑ x, D' x * |S'' x| ^ 4) + 8 * (KLd D' D'') ^ 4 := by
                rw [hD'.2, mul_one]
        have hS4 := discrete_abs_moment_le_of_subG hD' hτ₂0 hD'D''.2 4
        have hS4' : ∑ x, D' x * |S'' x| ^ 4 ≤ 16 * τ₂ ^ 4 := by
          rw [nat_ceil_div_two] at hS4
          norm_num [Nat.factorial] at hS4
          exact hS4
        have hkl4 : (KLd D' D'') ^ 4 ≤ τ₂ ^ 4 := by
          have h1 : KLd D' D'' ≤ τ₂ := by nlinarith
          have h2 : (KLd D' D'') ^ 4 ≤ τ₂ ^ 4 := pow_le_pow_left₀ hkl2_nn h1 4
          exact h2
        nlinarith [sq_nonneg τ₂]
      have hsqrt4 : Real.sqrt (∑ x, D' x * ((Real.log (D' x / D'' x)) ^ 2) ^ 2) ≤
          12 * τ₂ ^ 2 := by
        calc Real.sqrt (∑ x, D' x * ((Real.log (D' x / D'' x)) ^ 2) ^ 2)
            ≤ Real.sqrt ((12 * τ₂ ^ 2) ^ 2) := Real.sqrt_le_sqrt hmom4
          _ = 12 * τ₂ ^ 2 := Real.sqrt_sq (by positivity)
      have hfac_le : τ₁ + 2 * τ₁ ^ 2 ≤ 2 * τ₁ := by nlinarith
      have hfac_nn : 0 ≤ τ₁ + 2 * τ₁ ^ 2 := by positivity
      have hmul : Real.sqrt (∑ x, D' x * ((Real.log (D' x / D'' x)) ^ 2) ^ 2) *
          (τ₁ + 2 * τ₁ ^ 2) ≤ 25 * τ₁ * τ₂ ^ 2 := by
        have h1 : Real.sqrt (∑ x, D' x * ((Real.log (D' x / D'' x)) ^ 2) ^ 2) *
            (τ₁ + 2 * τ₁ ^ 2) ≤ (12 * τ₂ ^ 2) * (2 * τ₁) :=
          mul_le_mul hsqrt4 hfac_le hfac_nn (by positivity)
        nlinarith [sq_nonneg τ₂]
      linarith
    linarith
  have hpart2 : 2 * (τ₁ ^ 2 + τ₂ ^ 2) + 2 * μ₁ ^ 2 + 2 * μ₂ ^ 2 + 50 * τ₁ * τ₂ ^ 2 ≤
      4 * τ ^ 2 + 51 * τ ^ 3 := by
    have h1 : τ₁ ^ 2 ≤ τ ^ 2 := by nlinarith
    have h2 : τ₂ ^ 2 ≤ τ ^ 2 := by nlinarith
    have h3 : μ₁ ^ 2 ≤ τ ^ 4 / 4 := by nlinarith
    have h4 : μ₂ ^ 2 ≤ τ ^ 4 / 4 := by nlinarith
    have h5 : τ₁ * τ₂ ^ 2 ≤ τ ^ 3 := by nlinarith
    have h6 : τ ^ 4 ≤ τ ^ 3 := by nlinarith [sq_nonneg τ]
    linarith
  have hpart3 : 4 * τ ^ 2 + 51 * τ ^ 3 ≤ 4 * τ ^ 2 + 26 * τ ^ ((5 : ℝ) / 2) := by
    rw [rpow_five_halves hτ0]
    have hrt : Real.sqrt τ ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith⟩
    have hsq_rt : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ0
    have h3 : τ ^ 3 = τ ^ 2 * Real.sqrt τ * Real.sqrt τ := by nlinarith
    have h51 : 51 * τ ^ 3 ≤ 26 * (τ ^ 2 * Real.sqrt τ) := by
      rw [h3]
      have hnn : 0 ≤ τ ^ 2 * Real.sqrt τ := by positivity
      nlinarith
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

-- Helper lemmas for Lemma 4.3 (Group Privacy: Bounding the Subgaussian Standard)

theorem exp_le_quad_add_cubic_exp (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + |u| ^ 3 / 6 * Real.exp |u| := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    have h3 : ∀ x : ℝ, 0 ≤ x →
        0 ≤ 1 + (x + x ^ 2 + x ^ 3 / 6) * Real.exp x - Real.exp x := by
      refine nonneg_of_deriv_nonneg_Ici
        (f := fun t => 1 + (t + t ^ 2 + t ^ 3 / 6) * Real.exp t - Real.exp t)
        (f' := fun t => (3 * t + 3 / 2 * t ^ 2 + t ^ 3 / 6) * Real.exp t)
        (by norm_num) (fun t => ?_) (fun t ht => by positivity)
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have hp3 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (t ^ 2 / 2) t := by
        have h := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
        exact h.congr_deriv (by ring)
      have hd1 : HasDerivAt (fun t : ℝ => t + t ^ 2 + t ^ 3 / 6) (1 + 2 * t + t ^ 2 / 2) t :=
        ((hasDerivAt_id t).fun_add hp2).fun_add hp3
      have hd2 := hd1.fun_mul (Real.hasDerivAt_exp t)
      have hd3 := ((hasDerivAt_const t (1 : ℝ)).fun_add hd2).fun_sub (Real.hasDerivAt_exp t)
      exact hd3.congr_deriv (by ring)
    have h2 : ∀ x : ℝ, 0 ≤ x →
        0 ≤ 1 + x + (x ^ 2 / 2 + x ^ 3 / 6) * Real.exp x - Real.exp x := by
      refine nonneg_of_deriv_nonneg_Ici
        (f := fun t => 1 + t + (t ^ 2 / 2 + t ^ 3 / 6) * Real.exp t - Real.exp t)
        (f' := fun t => 1 + (t + t ^ 2 + t ^ 3 / 6) * Real.exp t - Real.exp t)
        (by norm_num) (fun t => ?_) h3
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        exact h.congr_deriv (by ring)
      have hp3 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (t ^ 2 / 2) t := by
        have h := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
        exact h.congr_deriv (by ring)
      have hd1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2 + t ^ 3 / 6) (t + t ^ 2 / 2) t :=
        hp2.fun_add hp3
      have hd2 := hd1.fun_mul (Real.hasDerivAt_exp t)
      have hd0 := (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      exact ((hd0.fun_add hd2).fun_sub (Real.hasDerivAt_exp t)).congr_deriv (by ring)
    have h1 : 0 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 * Real.exp u - Real.exp u := by
      refine nonneg_of_deriv_nonneg_Ici
        (f := fun t => 1 + t + t ^ 2 / 2 + t ^ 3 / 6 * Real.exp t - Real.exp t)
        (f' := fun t => 1 + t + (t ^ 2 / 2 + t ^ 3 / 6) * Real.exp t - Real.exp t)
        (by norm_num) (fun t => ?_) h2 u hu
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        exact h.congr_deriv (by ring)
      have hp3 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (t ^ 2 / 2) t := by
        have h := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
        exact h.congr_deriv (by ring)
      have hd0 : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2) (1 + t) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).fun_add hp2 |>.congr_deriv (by ring)
      have hd1 := hp3.fun_mul (Real.hasDerivAt_exp t)
      exact ((hd0.fun_add hd1).fun_sub (Real.hasDerivAt_exp t)).congr_deriv (by ring)
    linarith
  · push Not at hu
    have hv : 0 ≤ -u := by linarith
    have hneg : 0 ≤ 1 - (-u) + (-u) ^ 2 / 2 - Real.exp (-(-u)) := by
      refine nonneg_of_deriv_nonneg_Ici
        (f := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t))
        (f' := fun t => -1 + t + Real.exp (-t))
        (by norm_num) (fun t => ?_) (fun t _ => by linarith [Real.add_one_le_exp (-t)]) (-u) hv
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        exact h.congr_deriv (by ring)
      have hd0 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2) (-1 + t) t :=
        (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_add hp2).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_exp_neg_mul 1 t)
      exact (hd0.fun_sub hd1).congr_deriv (by ring)
    have hcub : 0 ≤ |u| ^ 3 / 6 * Real.exp |u| := by positivity
    have hneg' : Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
      have hrw : -(-u) = u := by ring
      rw [hrw] at hneg
      linarith
    linarith

theorem group_kld_bound {α : Type} [Fintype α] {D D' D'' : α → ℝ} {μ₁ τ₁ μ₂ τ₂ τ : ℝ}
    (hD : IsProb D) (hD' : IsProb D') (hD'' : IsProb D'')
    (hD_pos : PosSupport D) (hD'_pos : PosSupport D') (hD''_pos : PosSupport D'')
    (hτ₁0 : 0 ≤ τ₁) (hτ₂0 : 0 ≤ τ₂) (hτ₁τ : τ₁ ≤ τ) (hτ₂τ : τ₂ ≤ τ) (hτ4 : τ ≤ 1 / 4)
    (hμ₁ : μ₁ ≤ τ ^ 2 / 2) (hμ₂ : μ₂ ≤ τ ^ 2 / 2)
    (hDD' : DsubGd D D' μ₁ τ₁) (hD'D : DsubGd D' D μ₁ τ₁)
    (hD'D'' : DsubGd D' D'' μ₂ τ₂) (hD''D' : DsubGd D'' D' μ₂ τ₂) :
    KLd D D'' ≤ 11 / 4 * τ ^ 2 := by
  have h42 := prove_claim_23 D D' D'' μ₁ τ₁ μ₂ τ₂ hD hD' hD'' hD_pos hD'_pos hD''_pos
    hτ₁0 hτ₂0 (by linarith) hDD' hD'D hD'D'' hD''D'
  have hτ0 : 0 ≤ τ := le_trans hτ₁0 hτ₁τ
  have hμ₂_nn : 0 ≤ μ₂ := le_trans (kld_nonneg hD' hD'' hD'_pos hD''_pos) hD'D''.1
  have h1 : τ₁ * τ₂ ≤ τ ^ 2 := by nlinarith
  have h2 : τ₁ ^ 2 * τ₂ ≤ τ ^ 3 := by nlinarith
  have h3 : (τ₁ + 3 * τ₁ ^ 2) * μ₂ ≤ (τ + 3 * τ ^ 2) * (τ ^ 2 / 2) := by
    have ha : τ₁ + 3 * τ₁ ^ 2 ≤ τ + 3 * τ ^ 2 := by nlinarith
    exact mul_le_mul ha hμ₂ hμ₂_nn (by positivity)
  have h4 : τ ^ 3 ≤ 1 / 4 * τ ^ 2 := by nlinarith [sq_nonneg τ]
  have h5 : τ ^ 4 ≤ 1 / 16 * τ ^ 2 := by nlinarith [sq_nonneg τ]
  linarith

theorem group_mgf_universal {α : Type} [Fintype α] {D D' D'' : α → ℝ} {μ₁ τ₁ μ₂ τ₂ τ : ℝ}
    (hD : IsProb D) (hD' : IsProb D') (hD'' : IsProb D'')
    (hD_pos : PosSupport D) (hD'_pos : PosSupport D') (hD''_pos : PosSupport D'')
    (hτ₁0 : 0 ≤ τ₁) (hτ₂0 : 0 ≤ τ₂) (hτ₁τ : τ₁ ≤ τ) (hτ₂τ : τ₂ ≤ τ) (hτ4 : τ ≤ 1 / 4)
    (hμ₁ : μ₁ ≤ τ ^ 2 / 2) (hμ₂ : μ₂ ≤ τ ^ 2 / 2)
    (hDD' : DsubGd D D' μ₁ τ₁) (hD'D : DsubGd D' D μ₁ τ₁)
    (hD'D'' : DsubGd D' D'' μ₂ τ₂) (hD''D' : DsubGd D'' D' μ₂ τ₂) (t : ℝ) :
    ∑ x, D x * Real.exp (t * (Real.log (D x / D'' x) - KLd D D'')) ≤
      Real.exp (2 * t ^ 2 * τ ^ 2 + 21 / 4 * |t| * τ ^ 2 + τ ^ 2) := by
  have hτ0 : 0 ≤ τ := le_trans hτ₁0 hτ₁τ
  set a := KLd D' D
  set b := KLd D' D''
  set d := KLd D D''
  have ha0 : 0 ≤ a := kld_nonneg hD' hD hD'_pos hD_pos
  have hb0 : 0 ≤ b := kld_nonneg hD' hD'' hD'_pos hD''_pos
  have hd0 : 0 ≤ d := kld_nonneg hD hD'' hD_pos hD''_pos
  have ha_le : a ≤ τ ^ 2 / 2 := le_trans hD'D.1 hμ₁
  have hb_le : b ≤ τ ^ 2 / 2 := le_trans hD'D''.1 hμ₂
  have hd_le : d ≤ 11 / 4 * τ ^ 2 :=
    group_kld_bound hD hD' hD'' hD_pos hD'_pos hD''_pos hτ₁0 hτ₂0 hτ₁τ hτ₂τ hτ4 hμ₁ hμ₂
      hDD' hD'D hD'D'' hD''D'
  set S : α → ℝ := fun x => Real.log (D' x / D x) - a
  set S'' : α → ℝ := fun x => Real.log (D' x / D'' x) - b
  have hrew : ∑ x, D x * Real.exp (t * (Real.log (D x / D'' x) - d)) =
      Real.exp (-(t + 1) * a + t * b - t * d) *
        ∑ x, D' x * (Real.exp (-(t + 1) * S x) * Real.exp (t * S'' x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hlog1 : Real.log (D x / D'' x) = -Real.log (D' x / D x) + Real.log (D' x / D'' x) := by
      have h1 : Real.log (D x / D' x) = -Real.log (D' x / D x) := by
        rw [← Real.log_inv, inv_div]
      have h2 : Real.log (D x / D'' x) = Real.log (D x / D' x) + Real.log (D' x / D'' x) := by
        rw [← Real.log_mul (ne_of_gt (div_pos (hD_pos x) (hD'_pos x)))
          (ne_of_gt (div_pos (hD'_pos x) (hD''_pos x)))]
        congr 1
        have hne : D' x ≠ 0 := ne_of_gt (hD'_pos x)
        field_simp
      linarith
    have hD_eq : D x = D' x * Real.exp (-Real.log (D' x / D x)) := by
      rw [Real.exp_neg, Real.exp_log (div_pos (hD'_pos x) (hD_pos x))]
      have hDx : D x ≠ 0 := ne_of_gt (hD_pos x)
      have hD'x : D' x ≠ 0 := ne_of_gt (hD'_pos x)
      field_simp
    rw [hlog1]
    conv_lhs => arg 1; rw [hD_eq]
    rw [mul_assoc, ← Real.exp_add]
    have hmul_r : Real.exp (-(t + 1) * a + t * b - t * d) *
        (D' x * (Real.exp (-(t + 1) * S x) * Real.exp (t * S'' x))) =
        D' x * Real.exp ((-(t + 1) * a + t * b - t * d) + (-(t + 1) * S x + t * S'' x)) := by
      rw [Real.exp_add, Real.exp_add]; ring
    rw [hmul_r]
    congr 2
    dsimp only [S, S'']
    ring
  rw [hrew]
  have hcs := discrete_cauchy_schwarz hD'
    (fun x => Real.exp (-(t + 1) * S x)) (fun x => Real.exp (t * S'' x))
  have hsq1 : ∑ x, D' x * (Real.exp (-(t + 1) * S x)) ^ 2 ≤
      Real.exp (2 * (t + 1) ^ 2 * τ₁ ^ 2) := by
    have hterm : ∀ x, (Real.exp (-(t + 1) * S x)) ^ 2 = Real.exp ((-2 * (t + 1)) * S x) := by
      intro x; rw [sq, ← Real.exp_add]; congr 1; ring
    simp_rw [hterm]
    have h := hD'D.2 (-2 * (t + 1))
    have harg : (-2 * (t + 1)) ^ 2 * τ₁ ^ 2 / 2 = 2 * (t + 1) ^ 2 * τ₁ ^ 2 := by ring
    rwa [harg] at h
  have hsq2 : ∑ x, D' x * (Real.exp (t * S'' x)) ^ 2 ≤
      Real.exp (2 * t ^ 2 * τ₂ ^ 2) := by
    have hterm : ∀ x, (Real.exp (t * S'' x)) ^ 2 = Real.exp ((2 * t) * S'' x) := by
      intro x; rw [sq, ← Real.exp_add]; congr 1; ring
    simp_rw [hterm]
    have h := hD'D''.2 (2 * t)
    have harg : (2 * t) ^ 2 * τ₂ ^ 2 / 2 = 2 * t ^ 2 * τ₂ ^ 2 := by ring
    rwa [harg] at h
  have hrt1 : Real.sqrt (∑ x, D' x * (Real.exp (-(t + 1) * S x)) ^ 2) ≤
      Real.exp ((t + 1) ^ 2 * τ₁ ^ 2) := by
    calc Real.sqrt (∑ x, D' x * (Real.exp (-(t + 1) * S x)) ^ 2)
        ≤ Real.sqrt (Real.exp (2 * (t + 1) ^ 2 * τ₁ ^ 2)) := Real.sqrt_le_sqrt hsq1
      _ = Real.sqrt ((Real.exp ((t + 1) ^ 2 * τ₁ ^ 2)) ^ 2) := by
          congr 1; rw [pow_two (Real.exp _), ← Real.exp_add]; congr 1; ring
      _ = Real.exp ((t + 1) ^ 2 * τ₁ ^ 2) := Real.sqrt_sq (le_of_lt (Real.exp_pos _))
  have hrt2 : Real.sqrt (∑ x, D' x * (Real.exp (t * S'' x)) ^ 2) ≤
      Real.exp (t ^ 2 * τ₂ ^ 2) := by
    calc Real.sqrt (∑ x, D' x * (Real.exp (t * S'' x)) ^ 2)
        ≤ Real.sqrt (Real.exp (2 * t ^ 2 * τ₂ ^ 2)) := Real.sqrt_le_sqrt hsq2
      _ = Real.sqrt ((Real.exp (t ^ 2 * τ₂ ^ 2)) ^ 2) := by
          congr 1; rw [pow_two (Real.exp _), ← Real.exp_add]; congr 1; ring
      _ = Real.exp (t ^ 2 * τ₂ ^ 2) := Real.sqrt_sq (le_of_lt (Real.exp_pos _))
  have hprod : ∑ x, D' x * (Real.exp (-(t + 1) * S x) * Real.exp (t * S'' x)) ≤
      Real.exp ((t + 1) ^ 2 * τ₁ ^ 2 + t ^ 2 * τ₂ ^ 2) := by
    calc ∑ x, D' x * (Real.exp (-(t + 1) * S x) * Real.exp (t * S'' x))
        ≤ Real.sqrt (∑ x, D' x * (Real.exp (-(t + 1) * S x)) ^ 2) *
            Real.sqrt (∑ x, D' x * (Real.exp (t * S'' x)) ^ 2) := hcs
      _ ≤ Real.exp ((t + 1) ^ 2 * τ₁ ^ 2) * Real.exp (t ^ 2 * τ₂ ^ 2) :=
          mul_le_mul hrt1 hrt2 (Real.sqrt_nonneg _) (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((t + 1) ^ 2 * τ₁ ^ 2 + t ^ 2 * τ₂ ^ 2) := (Real.exp_add _ _).symm
  have hcomb : Real.exp (-(t + 1) * a + t * b - t * d) *
      ∑ x, D' x * (Real.exp (-(t + 1) * S x) * Real.exp (t * S'' x)) ≤
      Real.exp ((-(t + 1) * a + t * b - t * d) + ((t + 1) ^ 2 * τ₁ ^ 2 + t ^ 2 * τ₂ ^ 2)) := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left hprod (le_of_lt (Real.exp_pos _))
  refine le_trans hcomb (Real.exp_le_exp.mpr ?_)
  have hpre : -(t + 1) * a + t * b - t * d ≤ 13 / 4 * |t| * τ ^ 2 := by
    have hcoeff : |b - a - d| ≤ 13 / 4 * τ ^ 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hlin : -(t + 1) * a + t * b - t * d = -a + t * (b - a - d) := by ring
    rw [hlin]
    have htb : t * (b - a - d) ≤ |t| * |b - a - d| := by
      rw [← abs_mul]; exact le_abs_self _
    have hmul : |t| * |b - a - d| ≤ |t| * (13 / 4 * τ ^ 2) :=
      mul_le_mul_of_nonneg_left hcoeff (abs_nonneg t)
    linarith
  have hquad : (t + 1) ^ 2 * τ₁ ^ 2 + t ^ 2 * τ₂ ^ 2 ≤
      2 * t ^ 2 * τ ^ 2 + 2 * |t| * τ ^ 2 + τ ^ 2 := by
    have h1 : τ₁ ^ 2 ≤ τ ^ 2 := by nlinarith
    have h2 : τ₂ ^ 2 ≤ τ ^ 2 := by nlinarith
    have h3 : (t + 1) ^ 2 * τ₁ ^ 2 ≤ (t + 1) ^ 2 * τ ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have h4 : t ^ 2 * τ₂ ^ 2 ≤ t ^ 2 * τ ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have h5 : t ≤ |t| := le_abs_self t
    nlinarith [sq_nonneg τ]
  linarith

theorem group_sixth_moment_le {α : Type} [Fintype α] {D D' D'' : α → ℝ} {μ₁ τ₁ μ₂ τ₂ τ : ℝ}
    (hD : IsProb D) (hD' : IsProb D') (hD'' : IsProb D'')
    (hD_pos : PosSupport D) (hD'_pos : PosSupport D') (hD''_pos : PosSupport D'')
    (hτ₁0 : 0 ≤ τ₁) (hτ₂0 : 0 ≤ τ₂) (hτ₁τ : τ₁ ≤ τ) (hτ₂τ : τ₂ ≤ τ) (hτ4 : τ ≤ 1 / 4)
    (hμ₁ : μ₁ ≤ τ ^ 2 / 2) (hμ₂ : μ₂ ≤ τ ^ 2 / 2)
    (hDD' : DsubGd D D' μ₁ τ₁) (hD'D : DsubGd D' D μ₁ τ₁)
    (hD'D'' : DsubGd D' D'' μ₂ τ₂) (hD''D' : DsubGd D'' D' μ₂ τ₂) :
    Real.sqrt (∑ x, D x * (Real.log (D x / D'' x) - KLd D D'') ^ 6) ≤ 274 * τ ^ 3 := by
  have hτ0 : 0 ≤ τ := le_trans hτ₁0 hτ₁τ
  set S₁ : α → ℝ := fun x => Real.log (D x / D' x) - KLd D D'
  set S₂ : α → ℝ := fun x => Real.log (D' x / D'' x) - KLd D' D''
  set c : ℝ := KLd D D' + KLd D' D'' - KLd D D''
  have hkl1_nn : 0 ≤ KLd D D' := kld_nonneg hD hD' hD_pos hD'_pos
  have hkl1'_nn : 0 ≤ KLd D' D := kld_nonneg hD' hD hD'_pos hD_pos
  have hkl2_nn : 0 ≤ KLd D' D'' := kld_nonneg hD' hD'' hD'_pos hD''_pos
  have hkl12_nn : 0 ≤ KLd D D'' := kld_nonneg hD hD'' hD_pos hD''_pos
  have hkl12_le : KLd D D'' ≤ 11 / 4 * τ ^ 2 :=
    group_kld_bound hD hD' hD'' hD_pos hD'_pos hD''_pos hτ₁0 hτ₂0 hτ₁τ hτ₂τ hτ4 hμ₁ hμ₂
      hDD' hD'D hD'D'' hD''D'
  have hc_abs : |c| ≤ τ := by
    rw [abs_le]
    have h1 : KLd D D' ≤ τ ^ 2 / 2 := le_trans hDD'.1 hμ₁
    have h2 : KLd D' D'' ≤ τ ^ 2 / 2 := le_trans hD'D''.1 hμ₂
    constructor <;> nlinarith
  have hc6 : c ^ 6 ≤ τ ^ 6 := by
    have h1 : c ^ 6 = |c| ^ 6 := by
      have : (c ^ 2) ^ 3 = (|c| ^ 2) ^ 3 := by rw [sq_abs]
      linarith
    rw [h1]
    exact pow_le_pow_left₀ (abs_nonneg c) hc_abs 6
  have hS1_6 : ∑ x, D x * (S₁ x) ^ 6 ≤ 96 * τ ^ 6 := by
    have h := discrete_abs_moment_le_of_subG hD hτ₁0 hDD'.2 6
    rw [nat_ceil_div_two] at h
    norm_num [Nat.factorial] at h
    have heq : ∑ x, D x * (S₁ x) ^ 6 = ∑ x, D x * |S₁ x| ^ 6 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have : ((S₁ x) ^ 2) ^ 3 = (|S₁ x| ^ 2) ^ 3 := by rw [sq_abs]
      have : (S₁ x) ^ 6 = |S₁ x| ^ 6 := by linarith
      rw [this]
    rw [heq]
    have hpow : τ₁ ^ 6 ≤ τ ^ 6 := pow_le_pow_left₀ hτ₁0 hτ₁τ 6
    linarith
  have hS2_6 : ∑ x, D x * (S₂ x) ^ 6 ≤ 210 * τ ^ 6 := by
    rw [discrete_change_of_measure hD_pos hD'_pos (fun x => (S₂ x) ^ 6)]
    have hsum_nn : 0 ≤ ∑ x, D' x *
        ((S₂ x) ^ 6 * Real.exp (-(Real.log (D' x / D x) - KLd D' D))) :=
      Finset.sum_nonneg (fun x _ => mul_nonneg (hD'.1 x)
        (mul_nonneg (by positivity) (le_of_lt (Real.exp_pos _))))
    have hexp_le : Real.exp (-KLd D' D) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hdrop : Real.exp (-KLd D' D) *
        (∑ x, D' x * ((S₂ x) ^ 6 * Real.exp (-(Real.log (D' x / D x) - KLd D' D)))) ≤
        ∑ x, D' x * ((S₂ x) ^ 6 * Real.exp (-(Real.log (D' x / D x) - KLd D' D))) := by
      nlinarith
    have hY_mgf : ∀ lam : ℝ,
        ∑ x, D' x * Real.exp (lam * (-(Real.log (D' x / D x) - KLd D' D))) ≤
          Real.exp (lam ^ 2 * τ₁ ^ 2 / 2) := by
      intro lam
      have h := hD'D.2 (-lam)
      have harg1 : ∀ x, lam * (-(Real.log (D' x / D x) - KLd D' D)) =
          (-lam) * (Real.log (D' x / D x) - KLd D' D) := fun x => by ring
      have harg2 : (-lam) ^ 2 * τ₁ ^ 2 / 2 = lam ^ 2 * τ₁ ^ 2 / 2 := by ring
      simp_rw [harg1]
      rwa [harg2] at h
    have hsharp := discrete_expected_exp_sharp hD' hτ₁0 (by linarith : τ₁ ≤ 1 / 3) hY_mgf
      (X := fun x => (S₂ x) ^ 6)
    have hm6 : ∑ x, D' x * (S₂ x) ^ 6 ≤ 96 * τ ^ 6 := by
      have h := discrete_abs_moment_le_of_subG hD' hτ₂0 hD'D''.2 6
      rw [nat_ceil_div_two] at h
      norm_num [Nat.factorial] at h
      have heq : ∑ x, D' x * (S₂ x) ^ 6 = ∑ x, D' x * |S₂ x| ^ 6 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have : ((S₂ x) ^ 2) ^ 3 = (|S₂ x| ^ 2) ^ 3 := by rw [sq_abs]
        have : (S₂ x) ^ 6 = |S₂ x| ^ 6 := by linarith
        rw [this]
      rw [heq]
      have hpow : τ₂ ^ 6 ≤ τ ^ 6 := pow_le_pow_left₀ hτ₂0 hτ₂τ 6
      linarith
    have hm12 : ∑ x, D' x * ((S₂ x) ^ 6) ^ 2 ≤ (304 * τ ^ 6) ^ 2 := by
      have h := discrete_abs_moment_le_of_subG hD' hτ₂0 hD'D''.2 12
      rw [nat_ceil_div_two] at h
      norm_num [Nat.factorial] at h
      have heq : ∑ x, D' x * ((S₂ x) ^ 6) ^ 2 = ∑ x, D' x * |S₂ x| ^ 12 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have : ((S₂ x) ^ 2) ^ 6 = (|S₂ x| ^ 2) ^ 6 := by rw [sq_abs]
        have : ((S₂ x) ^ 6) ^ 2 = |S₂ x| ^ 12 := by linarith
        rw [this]
      rw [heq]
      have hpow : τ₂ ^ 12 ≤ τ ^ 12 := pow_le_pow_left₀ hτ₂0 hτ₂τ 12
      have hsq : (304 * τ ^ 6) ^ 2 = 92416 * τ ^ 12 := by ring
      have hnn : 0 ≤ τ ^ 12 := by positivity
      linarith
    have hrt12 : Real.sqrt (∑ x, D' x * ((S₂ x) ^ 6) ^ 2) ≤ 304 * τ ^ 6 := by
      calc Real.sqrt (∑ x, D' x * ((S₂ x) ^ 6) ^ 2)
          ≤ Real.sqrt ((304 * τ ^ 6) ^ 2) := Real.sqrt_le_sqrt hm12
        _ = 304 * τ ^ 6 := Real.sqrt_sq (by positivity)
    have hfac : τ₁ + 2 * τ₁ ^ 2 ≤ 3 / 8 := by nlinarith
    have hmul : Real.sqrt (∑ x, D' x * ((S₂ x) ^ 6) ^ 2) * (τ₁ + 2 * τ₁ ^ 2) ≤ 114 * τ ^ 6 := by
      have h1 := mul_le_mul hrt12 hfac (by positivity) (by positivity)
      linarith
    linarith
  have htot : ∑ x, D x * (Real.log (D x / D'' x) - KLd D D'') ^ 6 ≤ (274 * τ ^ 3) ^ 2 := by
    have hsplit : ∑ x, D x * (Real.log (D x / D'' x) - KLd D D'') ^ 6 ≤
        243 * ((∑ x, D x * (S₁ x) ^ 6) + (∑ x, D x * (S₂ x) ^ 6) + c ^ 6) := by
      have hpt : ∀ x, D x * (Real.log (D x / D'' x) - KLd D D'') ^ 6 ≤
          243 * (D x * (S₁ x) ^ 6 + D x * (S₂ x) ^ 6 + c ^ 6 * D x) := by
        intro x
        have hdecomp : Real.log (D x / D'' x) - KLd D D'' = S₁ x + S₂ x + c := by
          have hlog : Real.log (D x / D'' x) = Real.log (D x / D' x) + Real.log (D' x / D'' x) := by
            rw [← Real.log_mul (ne_of_gt (div_pos (hD_pos x) (hD'_pos x)))
              (ne_of_gt (div_pos (hD'_pos x) (hD''_pos x)))]
            congr 1
            have hne : D' x ≠ 0 := ne_of_gt (hD'_pos x)
            field_simp
          dsimp only [S₁, S₂, c]; linarith
        rw [hdecomp]
        have h6 := pow_six_add_three_le (S₁ x) (S₂ x) c
        have hDx := hD.1 x
        nlinarith
      calc ∑ x, D x * (Real.log (D x / D'' x) - KLd D D'') ^ 6
          ≤ ∑ x, 243 * (D x * (S₁ x) ^ 6 + D x * (S₂ x) ^ 6 + c ^ 6 * D x) :=
            Finset.sum_le_sum (fun x _ => hpt x)
        _ = 243 * ((∑ x, D x * (S₁ x) ^ 6) + (∑ x, D x * (S₂ x) ^ 6) +
              c ^ 6 * (∑ x, D x)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 243 * ((∑ x, D x * (S₁ x) ^ 6) + (∑ x, D x * (S₂ x) ^ 6) + c ^ 6) := by
            rw [hD.2, mul_one]
    have hsq : (274 * τ ^ 3) ^ 2 = 75076 * τ ^ 6 := by ring
    have hnn : 0 ≤ τ ^ 6 := by positivity
    linarith
  calc Real.sqrt (∑ x, D x * (Real.log (D x / D'' x) - KLd D D'') ^ 6)
      ≤ Real.sqrt ((274 * τ ^ 3) ^ 2) := Real.sqrt_le_sqrt htot
    _ = 274 * τ ^ 3 := Real.sqrt_sq (by positivity)

/-- Claim 24 (Lemma 4.3): Subgaussian standard bound for two-step group privacy. -/
def claim_24 : Prop :=
  ∀ {α : Type} [Fintype α] (D D' D'' : α → ℝ) (μ₁ τ₁ μ₂ τ₂ τ : ℝ),
    IsProb D → IsProb D' → IsProb D'' →
    PosSupport D → PosSupport D' → PosSupport D'' →
    0 ≤ τ₁ → 0 ≤ τ₂ → τ₁ ≤ τ → τ₂ ≤ τ → τ ≤ 1 / 4 →
    μ₁ ≤ τ ^ 2 / 2 → μ₂ ≤ τ ^ 2 / 2 →
    DsubGd D D' μ₁ τ₁ → DsubGd D' D μ₁ τ₁ →
    DsubGd D' D'' μ₂ τ₂ → DsubGd D'' D' μ₂ τ₂ →
    ∀ lam : ℝ,
      ∑ x, D x * Real.exp (lam * (Real.log (D x / D'' x) - KLd D D'')) ≤
        Real.exp (lam ^ 2 / 2 * (2 * τ + 34 * τ ^ ((3 : ℝ) / 2)) ^ 2)

theorem prove_claim_24 : claim_24 := by
  intro α _ D D' D'' μ₁ τ₁ μ₂ τ₂ τ hD hD' hD'' hD_pos hD'_pos hD''_pos
    hτ₁0 hτ₂0 hτ₁τ hτ₂τ hτ4 hμ₁ hμ₂ hDD' hD'D hD'D'' hD''D' lam
  have hτ0 : 0 ≤ τ := le_trans hτ₁0 hτ₁τ
  rcases eq_or_lt_of_le hτ0 with hτeq | hτ_pos
  · subst hτeq
    have hτ₁_eq : τ₁ = 0 := le_antisymm hτ₁τ hτ₁0
    have hτ₂_eq : τ₂ = 0 := le_antisymm hτ₂τ hτ₂0
    have hkl1_eq : KLd D D' = 0 :=
      le_antisymm (by have := dsubGd_kld_le_half_sq hD hD' hD_pos hD'_pos hDD'; rw [hτ₁_eq] at this; linarith)
        (kld_nonneg hD hD' hD_pos hD'_pos)
    have hkl2_eq : KLd D' D'' = 0 :=
      le_antisymm (by have := dsubGd_kld_le_half_sq hD' hD'' hD'_pos hD''_pos hD'D''; rw [hτ₂_eq] at this; linarith)
        (kld_nonneg hD' hD'' hD'_pos hD''_pos)
    have hsq1 : ∑ x, D x * (Real.log (D x / D' x)) ^ 2 = 0 := by
      have h1 := discrete_log_ratio_sq_le hD hDD'
      rw [hτ₁_eq, hkl1_eq] at h1
      exact le_antisymm (by linarith)
        (Finset.sum_nonneg (fun x _ => mul_nonneg (hD.1 x) (sq_nonneg _)))
    have hsq2 : ∑ x, D' x * (Real.log (D' x / D'' x)) ^ 2 = 0 := by
      have h1 := discrete_log_ratio_sq_le hD' hD'D''
      rw [hτ₂_eq, hkl2_eq] at h1
      exact le_antisymm (by linarith)
        (Finset.sum_nonneg (fun x _ => mul_nonneg (hD'.1 x) (sq_nonneg _)))
    have hlog0 : ∀ x, Real.log (D x / D'' x) = 0 := by
      intro x
      have h1 : D x * (Real.log (D x / D' x)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (hD.1 y) (sq_nonneg _))).mp
          hsq1 x (Finset.mem_univ x)
      have h2 : D' x * (Real.log (D' x / D'' x)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (hD'.1 y) (sq_nonneg _))).mp
          hsq2 x (Finset.mem_univ x)
      have hl1 : Real.log (D x / D' x) = 0 := by
        rcases mul_eq_zero.mp h1 with hDx0 | hsq0
        · exact absurd hDx0 (ne_of_gt (hD_pos x))
        · exact sq_eq_zero_iff.mp hsq0
      have hl2 : Real.log (D' x / D'' x) = 0 := by
        rcases mul_eq_zero.mp h2 with hD'x0 | hsq0
        · exact absurd hD'x0 (ne_of_gt (hD'_pos x))
        · exact sq_eq_zero_iff.mp hsq0
      have hlog : Real.log (D x / D'' x) = Real.log (D x / D' x) + Real.log (D' x / D'' x) := by
        rw [← Real.log_mul (ne_of_gt (div_pos (hD_pos x) (hD'_pos x)))
          (ne_of_gt (div_pos (hD'_pos x) (hD''_pos x)))]
        congr 1
        have hne : D' x ≠ 0 := ne_of_gt (hD'_pos x)
        field_simp
      linarith
    have hkl12 : KLd D D'' = 0 := by
      unfold KLd
      refine Finset.sum_eq_zero (fun x _ => by rw [hlog0 x, mul_zero])
    simp_rw [hlog0, hkl12, sub_self, mul_zero, Real.exp_zero, mul_one]
    rw [hD.2]
    norm_num
  · have hrt_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ_pos
    have hrt_le : Real.sqrt τ ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith⟩
    have hrt_sq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ0
    have hrhs_ge : lam ^ 2 * (2 * τ ^ 2 + 68 * τ ^ 2 * Real.sqrt τ) ≤
        lam ^ 2 / 2 * (2 * τ + 34 * τ ^ ((3 : ℝ) / 2)) ^ 2 := by
      rw [rpow_three_halves hτ0]
      have hexp : lam ^ 2 / 2 * (2 * τ + 34 * (τ * Real.sqrt τ)) ^ 2 =
          lam ^ 2 * (2 * τ ^ 2 + 68 * τ ^ 2 * Real.sqrt τ) +
            578 * lam ^ 2 * τ ^ 2 * (Real.sqrt τ) ^ 2 := by ring
      rw [hexp]
      have hnn : 0 ≤ 578 * lam ^ 2 * τ ^ 2 * (Real.sqrt τ) ^ 2 := by positivity
      linarith
    by_cases hcase : 1 / (5 * Real.sqrt τ) ≤ |lam|
    · have huniv := group_mgf_universal hD hD' hD'' hD_pos hD'_pos hD''_pos
        hτ₁0 hτ₂0 hτ₁τ hτ₂τ hτ4 hμ₁ hμ₂ hDD' hD'D hD'D'' hD''D' lam
      refine le_trans huniv (Real.exp_le_exp.mpr (le_trans ?_ hrhs_ge))
      have h1_le : 1 ≤ 5 * |lam| * Real.sqrt τ := by
        have hden : 0 < 5 * Real.sqrt τ := by positivity
        have hm := (div_le_iff₀ hden).mp hcase
        linarith
      have habs_sq : |lam| ^ 2 = lam ^ 2 := sq_abs lam
      have ht1 : 21 / 4 * |lam| * τ ^ 2 ≤ 105 / 4 * lam ^ 2 * τ ^ 2 * Real.sqrt τ := by
        have hm := mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ 21 / 4 * |lam| * τ ^ 2)
        have hrw : 21 / 4 * |lam| * τ ^ 2 * (5 * |lam| * Real.sqrt τ) =
            105 / 4 * |lam| ^ 2 * τ ^ 2 * Real.sqrt τ := by ring
        rw [hrw, habs_sq] at hm
        linarith
      have ht2 : τ ^ 2 ≤ 25 / 2 * lam ^ 2 * τ ^ 2 * Real.sqrt τ := by
        have h1sq : 1 ≤ (5 * |lam| * Real.sqrt τ) ^ 2 := by nlinarith
        have h1sq' : 1 ≤ 25 * lam ^ 2 * τ := by
          have : (5 * |lam| * Real.sqrt τ) ^ 2 = 25 * |lam| ^ 2 * (Real.sqrt τ * Real.sqrt τ) := by
            ring
          rw [this, habs_sq, hrt_sq] at h1sq
          exact h1sq
        have h2 : τ ^ 2 ≤ 25 * lam ^ 2 * τ ^ 3 := by
          have := mul_le_mul_of_nonneg_left h1sq' (sq_nonneg τ)
          linarith
        have h3 : τ ^ 3 ≤ 1 / 2 * (τ ^ 2 * Real.sqrt τ) := by
          have hτ3 : τ ^ 3 = τ ^ 2 * Real.sqrt τ * Real.sqrt τ := by nlinarith
          rw [hτ3]
          have hnn : 0 ≤ τ ^ 2 * Real.sqrt τ := by positivity
          nlinarith
        nlinarith [sq_nonneg lam]
      have hnn_rt : 0 ≤ lam ^ 2 * τ ^ 2 * Real.sqrt τ := by positivity
      linarith
    · push Not at hcase
      set Z : α → ℝ := fun x => Real.log (D x / D'' x) - KLd D D''
      have hZ_mean : ∑ x, D x * Z x = 0 := by
        have hpt : ∀ x, D x * Z x = D x * Real.log (D x / D'' x) - KLd D D'' * D x := by
          intro x; dsimp only [Z]; ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hD.2, mul_one]
        exact sub_self (KLd D D'')
      have hZ_sq : ∑ x, D x * (Z x) ^ 2 ≤ 4 * τ ^ 2 + 26 * τ ^ 2 * Real.sqrt τ := by
        have hvar : ∑ x, D x * (Z x) ^ 2 =
            (∑ x, D x * (Real.log (D x / D'' x)) ^ 2) - (KLd D D'') ^ 2 := by
          have hpt : ∀ x, D x * (Z x) ^ 2 =
              D x * (Real.log (D x / D'' x)) ^ 2 -
                2 * KLd D D'' * (D x * Real.log (D x / D'' x)) +
                (KLd D D'') ^ 2 * D x := by
            intro x; dsimp only [Z]; ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hD.2]
          change (∑ x, D x * (Real.log (D x / D'' x)) ^ 2) -
            2 * KLd D D'' * KLd D D'' + (KLd D D'') ^ 2 * 1 = _
          ring
        have h44 := prove_claim_25 D D' D'' μ₁ τ₁ μ₂ τ₂ τ hD hD' hD'' hD_pos hD'_pos hD''_pos
          hτ₁0 hτ₂0 hτ₁τ hτ₂τ hτ4 hμ₁ hμ₂ hDD' hD'D hD'D'' hD''D'
        have h44_le : ∑ x, D x * (Real.log (D x / D'' x)) ^ 2 ≤
            4 * τ ^ 2 + 26 * τ ^ 2 * Real.sqrt τ := by
          have h1 := le_trans h44.1 (le_trans h44.2.1 h44.2.2)
          rw [rpow_five_halves hτ0] at h1
          linarith
        have hkl_sq_nn : 0 ≤ (KLd D D'') ^ 2 := sq_nonneg _
        linarith
      have hpoint : ∑ x, D x * Real.exp (lam * Z x) ≤
          1 + lam ^ 2 / 2 * (∑ x, D x * (Z x) ^ 2) +
            |lam| ^ 3 / 6 * (∑ x, D x * (|Z x| ^ 3 * Real.exp (|lam| * |Z x|))) := by
        have hstep : ∑ x, D x * Real.exp (lam * Z x) ≤
            ∑ x, (D x + lam * (D x * Z x) + lam ^ 2 / 2 * (D x * (Z x) ^ 2) +
              |lam| ^ 3 / 6 * (D x * (|Z x| ^ 3 * Real.exp (|lam| * |Z x|)))) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          have h1 := exp_le_quad_add_cubic_exp (lam * Z x)
          rw [abs_mul, mul_pow] at h1
          have hDx := hD.1 x
          have hmul := mul_le_mul_of_nonneg_left h1 hDx
          have hrw : D x * (1 + lam * Z x + (lam * Z x) ^ 2 / 2 +
              |lam| ^ 3 * |Z x| ^ 3 / 6 * Real.exp (|lam| * |Z x|)) =
              D x + lam * (D x * Z x) + lam ^ 2 / 2 * (D x * (Z x) ^ 2) +
                |lam| ^ 3 / 6 * (D x * (|Z x| ^ 3 * Real.exp (|lam| * |Z x|))) := by ring
          linarith
        calc ∑ x, D x * Real.exp (lam * Z x)
            ≤ (∑ x, D x) + lam * (∑ x, D x * Z x) + lam ^ 2 / 2 * (∑ x, D x * (Z x) ^ 2) +
                |lam| ^ 3 / 6 * (∑ x, D x * (|Z x| ^ 3 * Real.exp (|lam| * |Z x|))) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
              exact hstep
          _ = 1 + lam ^ 2 / 2 * (∑ x, D x * (Z x) ^ 2) +
                |lam| ^ 3 / 6 * (∑ x, D x * (|Z x| ^ 3 * Real.exp (|lam| * |Z x|))) := by
              rw [hD.2, hZ_mean]; ring
      have hcs := discrete_cauchy_schwarz hD
        (fun x => |Z x| ^ 3) (fun x => Real.exp (|lam| * |Z x|))
      have hrtZ6 : Real.sqrt (∑ x, D x * (|Z x| ^ 3) ^ 2) ≤ 274 * τ ^ 3 := by
        have heq : ∑ x, D x * (|Z x| ^ 3) ^ 2 = ∑ x, D x * (Z x) ^ 6 := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have : (|Z x| ^ 2) ^ 3 = ((Z x) ^ 2) ^ 3 := by rw [sq_abs]
          have : (|Z x| ^ 3) ^ 2 = (Z x) ^ 6 := by linarith
          rw [this]
        rw [heq]
        exact group_sixth_moment_le hD hD' hD'' hD_pos hD'_pos hD''_pos
          hτ₁0 hτ₂0 hτ₁τ hτ₂τ hτ4 hμ₁ hμ₂ hDD' hD'D hD'D'' hD''D'
      have hrtExp : Real.sqrt (∑ x, D x * (Real.exp (|lam| * |Z x|)) ^ 2) ≤ 2 := by
        have hsplit_exp : ∑ x, D x * (Real.exp (|lam| * |Z x|)) ^ 2 ≤
            (∑ x, D x * Real.exp ((2 * lam) * Z x)) +
              (∑ x, D x * Real.exp ((-2 * lam) * Z x)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun x _ => ?_)
          have hpt : (Real.exp (|lam| * |Z x|)) ^ 2 ≤
              Real.exp ((2 * lam) * Z x) + Real.exp ((-2 * lam) * Z x) := by
            have h1 : (Real.exp (|lam| * |Z x|)) ^ 2 = Real.exp (|2 * lam * Z x|) := by
              rw [sq, ← Real.exp_add, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
            rw [h1]
            rcases abs_cases (2 * lam * Z x) with ⟨heq, _⟩ | ⟨heq, _⟩
            · rw [heq]
              have hpos := Real.exp_pos ((-2 * lam) * Z x)
              linarith
            · rw [heq]
              have hrw : -(2 * lam * Z x) = (-2 * lam) * Z x := by ring
              rw [hrw]
              have hpos := Real.exp_pos ((2 * lam) * Z x)
              linarith
          have hDx := hD.1 x
          nlinarith
        have hpos_m := group_mgf_universal hD hD' hD'' hD_pos hD'_pos hD''_pos
          hτ₁0 hτ₂0 hτ₁τ hτ₂τ hτ4 hμ₁ hμ₂ hDD' hD'D hD'D'' hD''D' (2 * lam)
        have hneg_m := group_mgf_universal hD hD' hD'' hD_pos hD'_pos hD''_pos
          hτ₁0 hτ₂0 hτ₁τ hτ₂τ hτ4 hμ₁ hμ₂ hDD' hD'D hD'D'' hD''D' (-2 * lam)
        have hlam_bd : |lam| * Real.sqrt τ ≤ 1 / 5 := by
          have hden : 0 < 5 * Real.sqrt τ := by positivity
          have hm := (lt_div_iff₀ hden).mp hcase
          linarith
        have hlam_sq_bd : lam ^ 2 * τ ≤ 1 / 25 := by
          have hnn : 0 ≤ |lam| * Real.sqrt τ := by positivity
          have h1 : (|lam| * Real.sqrt τ) ^ 2 ≤ (1 / 5) ^ 2 := by nlinarith
          have h2 : (|lam| * Real.sqrt τ) ^ 2 = lam ^ 2 * τ := by
            calc (|lam| * Real.sqrt τ) ^ 2 = |lam| ^ 2 * (Real.sqrt τ * Real.sqrt τ) := by ring
              _ = lam ^ 2 * τ := by rw [sq_abs, hrt_sq]
          linarith
        have hexp_arg_le : ∀ s : ℝ, |s| = 2 * |lam| →
            2 * s ^ 2 * τ ^ 2 + 21 / 4 * |s| * τ ^ 2 + τ ^ 2 ≤ 1 / 2 := by
          intro s hs
          have hs_sq : s ^ 2 = 4 * lam ^ 2 := by
            have : |s| ^ 2 = (2 * |lam|) ^ 2 := by rw [hs]
            rw [sq_abs] at this
            have : (2 * |lam|) ^ 2 = 4 * lam ^ 2 := by
              calc (2 * |lam|) ^ 2 = 4 * |lam| ^ 2 := by ring
                _ = 4 * lam ^ 2 := by rw [sq_abs]
            linarith
          rw [hs, hs_sq]
          have ht1 : 8 * lam ^ 2 * τ ^ 2 ≤ 8 / 100 := by
            have : 8 * lam ^ 2 * τ ^ 2 = 8 * (lam ^ 2 * τ) * τ := by ring
            rw [this]
            have hnn : 0 ≤ lam ^ 2 * τ := by positivity
            nlinarith
          have ht2 : 21 / 2 * |lam| * τ ^ 2 ≤ 21 / 80 := by
            have hτ_eq : τ ^ 2 = Real.sqrt τ * (τ * Real.sqrt τ) := by nlinarith
            have hrw : 21 / 2 * |lam| * τ ^ 2 = 21 / 2 * (|lam| * Real.sqrt τ) * (τ * Real.sqrt τ) := by
              rw [hτ_eq]; ring
            rw [hrw]
            have h1 : τ * Real.sqrt τ ≤ 1 / 8 := by nlinarith
            have hnn : 0 ≤ |lam| * Real.sqrt τ := by positivity
            nlinarith
          have ht3 : τ ^ 2 ≤ 1 / 16 := by nlinarith
          linarith
        have hb1 : Real.exp (2 * (2 * lam) ^ 2 * τ ^ 2 + 21 / 4 * |2 * lam| * τ ^ 2 + τ ^ 2) ≤
            Real.exp (1 / 2) := Real.exp_le_exp.mpr
          (hexp_arg_le (2 * lam) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]))
        have hb2 : Real.exp (2 * (-2 * lam) ^ 2 * τ ^ 2 + 21 / 4 * |-2 * lam| * τ ^ 2 + τ ^ 2) ≤
            Real.exp (1 / 2) := Real.exp_le_exp.mpr
          (hexp_arg_le (-2 * lam) (by
            have : |-2 * lam| = |-(2 * lam)| := by congr 1; ring
            rw [this, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]))
        have hehalf : Real.exp (1 / 2) ≤ 2 := by
          have h1 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]; norm_num
          have h2 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          nlinarith [Real.exp_pos (1 / 2)]
        have hsum_le4 : ∑ x, D x * (Real.exp (|lam| * |Z x|)) ^ 2 ≤ 4 := by
          linarith
        calc Real.sqrt (∑ x, D x * (Real.exp (|lam| * |Z x|)) ^ 2)
            ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsum_le4
          _ = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hrem : |lam| ^ 3 / 6 * (∑ x, D x * (|Z x| ^ 3 * Real.exp (|lam| * |Z x|))) ≤
          19 * lam ^ 2 * τ ^ 2 * Real.sqrt τ := by
        have hcs_le : ∑ x, D x * (|Z x| ^ 3 * Real.exp (|lam| * |Z x|)) ≤ (274 * τ ^ 3) * 2 :=
          le_trans hcs (mul_le_mul hrtZ6 hrtExp (Real.sqrt_nonneg _) (by positivity))
        have h1 : |lam| ^ 3 / 6 * (∑ x, D x * (|Z x| ^ 3 * Real.exp (|lam| * |Z x|))) ≤
            274 / 3 * |lam| ^ 3 * τ ^ 3 := by
          have hm := mul_le_mul_of_nonneg_left hcs_le (by positivity : 0 ≤ |lam| ^ 3 / 6)
          linarith
        have hlam_bd : |lam| * Real.sqrt τ ≤ 1 / 5 := by
          have hden : 0 < 5 * Real.sqrt τ := by positivity
          have hm := (lt_div_iff₀ hden).mp hcase
          linarith
        have h2 : |lam| ^ 3 * τ ^ 3 ≤ 1 / 5 * lam ^ 2 * τ ^ 2 * Real.sqrt τ := by
          have hcube : |lam| ^ 3 = lam ^ 2 * |lam| := by
            calc |lam| ^ 3 = |lam| ^ 2 * |lam| := by ring
              _ = lam ^ 2 * |lam| := by rw [sq_abs]
          have hτ3 : τ ^ 3 = τ ^ 2 * Real.sqrt τ * Real.sqrt τ := by nlinarith
          have hrw : |lam| ^ 3 * τ ^ 3 = (|lam| * Real.sqrt τ) * (lam ^ 2 * τ ^ 2 * Real.sqrt τ) := by
            rw [hcube, hτ3]; ring
          rw [hrw]
          have hnn : 0 ≤ lam ^ 2 * τ ^ 2 * Real.sqrt τ := by positivity
          nlinarith
        have hnn : 0 ≤ lam ^ 2 * τ ^ 2 * Real.sqrt τ := by positivity
        linarith
      have hquad : lam ^ 2 / 2 * (∑ x, D x * (Z x) ^ 2) ≤
          lam ^ 2 * (2 * τ ^ 2 + 13 * τ ^ 2 * Real.sqrt τ) := by
        have hm := mul_le_mul_of_nonneg_left hZ_sq (by positivity : 0 ≤ lam ^ 2 / 2)
        linarith
      have htot : ∑ x, D x * Real.exp (lam * Z x) ≤
          1 + lam ^ 2 * (2 * τ ^ 2 + 32 * τ ^ 2 * Real.sqrt τ) := by
        linarith
      have hexp1 : 1 + lam ^ 2 * (2 * τ ^ 2 + 32 * τ ^ 2 * Real.sqrt τ) ≤
          Real.exp (lam ^ 2 * (2 * τ ^ 2 + 32 * τ ^ 2 * Real.sqrt τ)) := by
        have := Real.add_one_le_exp (lam ^ 2 * (2 * τ ^ 2 + 32 * τ ^ 2 * Real.sqrt τ))
        linarith
      have hnn : 0 ≤ lam ^ 2 * τ ^ 2 * Real.sqrt τ := by positivity
      have hexp2 : lam ^ 2 * (2 * τ ^ 2 + 32 * τ ^ 2 * Real.sqrt τ) ≤
          lam ^ 2 * (2 * τ ^ 2 + 68 * τ ^ 2 * Real.sqrt τ) := by linarith
      exact le_trans htot (le_trans hexp1 (Real.exp_le_exp.mpr (le_trans hexp2 hrhs_ge)))

/-- Claim 26 (Claim 4.5, as printed): Higher-order Taylor remainder bound in Case II.
    Literally false as printed because `33 + 32 = 65 > 55`. -/
def claim_26 : Prop :=
  ∀ {α : Type} [Fintype α] (D D' D'' : α → ℝ) (μ₁ τ₁ μ₂ τ₂ τ lam : ℝ),
    IsProb D → IsProb D' → IsProb D'' →
    PosSupport D → PosSupport D' → PosSupport D'' →
    0 ≤ τ₁ → 0 ≤ τ₂ → τ₁ ≤ τ → τ₂ ≤ τ → 0 < τ → τ ≤ 1 / 4 →
    μ₁ ≤ τ ^ 2 / 2 → μ₂ ≤ τ ^ 2 / 2 →
    |lam| < 1 / (8 * Real.sqrt τ) →
    DsubGd D D' μ₁ τ₁ → DsubGd D' D μ₁ τ₁ →
    DsubGd D' D'' μ₂ τ₂ → DsubGd D'' D' μ₂ τ₂ →
    (∑' k : ℕ, lam ^ (k + 3) / (((k + 3).factorial : ℕ) : ℝ) *
        (∑ x, D x * (Real.log (D x / D'' x)) ^ (k + 3))) ≤
      33 * τ₁ ^ ((5 : ℝ) / 2) * lam ^ 2 + 32 * τ₂ ^ ((5 : ℝ) / 2) * lam ^ 2 ∧
    33 * τ₁ ^ ((5 : ℝ) / 2) * lam ^ 2 + 32 * τ₂ ^ ((5 : ℝ) / 2) * lam ^ 2 ≤
      55 * τ ^ ((5 : ℝ) / 2) * lam ^ 2

theorem refute_claim_26 : ¬ claim_26 := by
  intro h
  let p : Unit → ℝ := fun _ => 1
  have hp : IsProb p := ⟨fun _ => by norm_num, by simp [p]⟩
  have hp_pos : PosSupport p := fun _ => by norm_num
  have hsub : DsubGd p p 0 (1 / 4) := self_dsubGd hp hp_pos (by norm_num)
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlam : |(1 / 8 : ℝ)| < 1 / (8 * Real.sqrt (1 / 4 : ℝ)) := by
    rw [hsqrt]; norm_num
  have hspec := h p p p 0 (1 / 4) 0 (1 / 4) (1 / 4) (1 / 8)
    hp hp hp hp_pos hp_pos hp_pos
    (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) le_rfl
    (by norm_num) (by norm_num) hlam hsub hsub hsub hsub
  have h2 := hspec.2
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ ((5 : ℝ) / 2) * (1 / 8 : ℝ) ^ 2 := by
    apply mul_pos
    · exact Real.rpow_pos_of_pos (by norm_num) _
    · norm_num
  nlinarith

/-- Claim 27 (Fact 4.6, as printed): (a + b)^k ≤ 2^(k - 1) * (a^k + b^k) for all reals a, b and k ≥ 1.
    Literally false as printed without nonnegativity of a, b (fails at k = 3, a = -1, b = 0). -/
def claim_27 : Prop :=
  ∀ (k a b : ℝ), 1 ≤ k → (a + b) ^ k ≤ 2 ^ (k - 1) * (a ^ k + b ^ k)

theorem refute_claim_27 : ¬ claim_27 := by
  intro h
  have hspec := h 3 (-1) 0 (by norm_num)
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have h2 : (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, Real.rpow_natCast] at hspec
  rw [h3, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at hspec
  norm_num at hspec

/-- Claim 28 (Fact 4.6, intended): (a + b)^k ≤ 2^(k - 1) * (a^k + b^k) for a, b ≥ 0 and k ≥ 1. -/
def claim_28 : Prop :=
  ∀ (k a b : ℝ), 1 ≤ k → 0 ≤ a → 0 ≤ b → (a + b) ^ k ≤ 2 ^ (k - 1) * (a ^ k + b ^ k)

theorem prove_claim_28 : claim_28 := by
  intro k a b hk ha hb
  let x : NNReal := ⟨a, ha⟩
  let y : NNReal := ⟨b, hb⟩
  have h := NNReal.coe_le_coe.mpr (NNReal.rpow_add_le_mul_rpow_add_rpow x y hk)
  simp only [NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat] at h
  exact h

end Audit.A3633
