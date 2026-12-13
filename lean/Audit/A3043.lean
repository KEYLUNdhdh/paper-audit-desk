import Mathlib

set_option autoImplicit false

namespace Audit.A3043

open MeasureTheory Set Filter
open scoped ComplexInnerProductSpace ENNReal Real

-- ============================================================
-- Shared definitions for arXiv:1501.01014v3
-- ============================================================

-- Hilbert-Schmidt operator on a complex Hilbert space
def IsHilbertSchmidt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) : Prop :=
  ∀ (ι : Type) (b : HilbertBasis ι ℂ H), Summable fun i : ι => ‖T (b i)‖ ^ 2

lemma memLp_shiftedConjL2 (g : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    MemLp (fun y : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) *
      starRingEnd ℂ (g y)) 2 (volume : Measure ℝ) := by
  have hg : MemLp (fun y : ℝ => (g y : ℂ)) 2 (volume : Measure ℝ) := Lp.memLp g
  have hconj_meas : AEStronglyMeasurable (fun y : ℝ => starRingEnd ℂ (g y)) (volume : Measure ℝ) :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) *
        starRingEnd ℂ (g y)) (volume : Measure ℝ) := by
    have hc : Continuous fun y : ℝ =>
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) := by fun_prop
    exact hc.aestronglyMeasurable.mul hconj_meas
  refine lt_of_le_of_lt ?_ hg.eLpNorm_lt_top
  refine eLpNorm_mono_ae hmeas (Filter.Eventually.of_forall fun y => ?_)
  have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ))‖ = 1 := by
    have : -2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ) =
        ((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexp, one_mul, Complex.norm_conj]

-- For each x : ℝ and g ∈ L^2(ℝ), the L^2 function h_x(y) = exp(-2π i x y) * conj(g(y))
noncomputable def shiftedConjL2 (g : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_shiftedConjL2 g x).toLp _

lemma norm_shiftedConjL2 (g : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    ‖shiftedConjL2 g x‖ = ‖g‖ := by
  rw [shiftedConjL2, Lp.norm_toLp, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (memLp_shiftedConjL2 g x).aestronglyMeasurable
    (Lp.memLp g).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ))‖ = 1 := by
    have : -2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ) =
        ((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexp, one_mul, Complex.norm_conj]

lemma inner_shiftedConjL2 (g φ : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    ⟪shiftedConjL2 g x, φ⟫ =
      ∫ y : ℝ, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) * g y * φ y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_shiftedConjL2 g x)] with y hy
  dsimp only [shiftedConjL2]
  rw [hy, RCLike.inner_apply, mul_comm]
  change (starRingEnd ℂ) (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) * starRingEnd ℂ (g y)) * φ y = _
  rw [map_mul, Complex.conj_conj, ← Complex.exp_conj]
  have hconj_arg : (starRingEnd ℂ) (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) =
      2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ) := by
    simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj_arg, mul_assoc]

-- Pointwise formula for G(ψ) = f(q) g(p) ψ:
-- (G ψ)(x) = f(x) * ∫ y, exp(2π i x y) * g(y) * (𝓕 ψ)(y) dy
noncomputable def fgFun (f g ψ : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) : ℂ :=
  f x * ∫ y : ℝ, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) * g y *
    (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ) y

lemma fgFun_eq_mul_inner (f g ψ : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    fgFun f g ψ x = f x * ⟪shiftedConjL2 g x, MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ⟫ := by
  rw [fgFun, inner_shiftedConjL2]

lemma continuous_inner_shiftedConjL2 (g φ : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous fun x : ℝ => ⟪shiftedConjL2 g x, φ⟫ := by
  have hEq : (fun x : ℝ => ⟪shiftedConjL2 g x, φ⟫) =
      fun x : ℝ => ∫ y : ℝ, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) * g y * φ y := by
    ext x; exact inner_shiftedConjL2 g φ x
  rw [hEq]
  have hbound : Integrable (fun y : ℝ => ‖g y‖ * ‖φ y‖) (volume : Measure ℝ) := by
    have hg : MemLp (fun y : ℝ => ‖g y‖) 2 (volume : Measure ℝ) := (Lp.memLp g).norm
    have hφ : MemLp (fun y : ℝ => ‖φ y‖) 2 (volume : Measure ℝ) := (Lp.memLp φ).norm
    exact hg.integrable_mul hφ
  refine continuous_of_dominated (bound := fun y : ℝ => ‖g y‖ * ‖φ y‖) ?_ ?_ hbound ?_
  · intro x
    have hc : Continuous fun y : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) := by fun_prop
    exact (hc.aestronglyMeasurable.mul (Lp.memLp g).aestronglyMeasurable).mul
      (Lp.memLp φ).aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall fun y => ?_
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ) =
          ((2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hexp, one_mul]
  · refine Filter.Eventually.of_forall fun y => ?_
    fun_prop

lemma memLp_fgFun (f g ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fgFun f g ψ) 2 (volume : Measure ℝ) := by
  have hEq : fgFun f g ψ = fun x =>
      f x * ⟪shiftedConjL2 g x, MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ⟫ := by
    ext x; exact fgFun_eq_mul_inner f g ψ x
  rw [hEq]
  have hf : MemLp (fun x : ℝ => (f x : ℂ)) 2 (volume : Measure ℝ) := Lp.memLp f
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => f x * ⟪shiftedConjL2 g x, MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ⟫)
      (volume : Measure ℝ) :=
    hf.aestronglyMeasurable.mul
      (continuous_inner_shiftedConjL2 g (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ)).aestronglyMeasurable
  have hle : eLpNorm
      (fun x : ℝ => f x * ⟪shiftedConjL2 g x, MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ⟫)
      2 (volume : Measure ℝ) ≤
      eLpNorm (fun x : ℝ => (‖g‖ * ‖ψ‖) • (f x : ℂ)) 2 (volume : Measure ℝ) := by
    refine eLpNorm_mono_ae hmeas (Filter.Eventually.of_forall fun x => ?_)
    have hcs : ‖⟪shiftedConjL2 g x, MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ⟫‖ ≤ ‖g‖ * ‖ψ‖ := by
      calc ‖⟪shiftedConjL2 g x, MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ⟫‖
          ≤ ‖shiftedConjL2 g x‖ * ‖MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ‖ := norm_inner_le_norm _ _
        _ = ‖g‖ * ‖ψ‖ := by rw [norm_shiftedConjL2, (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).norm_map]
    rw [norm_mul, norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg g) (norm_nonneg ψ)), mul_comm]
    exact mul_le_mul_of_nonneg_right hcs (norm_nonneg (f x))
  exact lt_of_le_of_lt hle (hf.const_smul (‖g‖ * ‖ψ‖)).eLpNorm_lt_top

-- The bounded linear operator G = f(q) g(p) on L^2(ℝ)
noncomputable def fgOperator (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ψ => (memLp_fgFun f g ψ).toLp (fgFun f g ψ)
      map_add' := fun ψ1 ψ2 => by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_fgFun f g (ψ1 + ψ2)),
          MemLp.coeFn_toLp (memLp_fgFun f g ψ1),
          MemLp.coeFn_toLp (memLp_fgFun f g ψ2),
          Lp.coeFn_add ((memLp_fgFun f g ψ1).toLp _) ((memLp_fgFun f g ψ2).toLp _)] with x hx hx1 hx2 hadd
        rw [hx, hadd, Pi.add_apply, hx1, hx2]
        simp only [fgFun_eq_mul_inner, map_add, inner_add_right, mul_add]
      map_smul' := fun c ψ => by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_fgFun f g (c • ψ)),
          MemLp.coeFn_toLp (memLp_fgFun f g ψ),
          Lp.coeFn_smul c ((memLp_fgFun f g ψ).toLp _)] with x hx hx1 hsmul
        rw [hx, RingHom.id_apply, hsmul, Pi.smul_apply, hx1, smul_eq_mul]
        simp only [fgFun_eq_mul_inner, map_smul, inner_smul_right]
        ring }
    (‖f‖ * ‖g‖)
    (fun ψ => by
      change ‖(memLp_fgFun f g ψ).toLp (fgFun f g ψ)‖ ≤ ‖f‖ * ‖g‖ * ‖ψ‖
      rw [Lp.norm_toLp]
      have hle : eLpNorm (fgFun f g ψ) 2 (volume : Measure ℝ) ≤
          eLpNorm (fun x : ℝ => (‖g‖ * ‖ψ‖) • (f x : ℂ)) 2 (volume : Measure ℝ) := by
        refine eLpNorm_mono_ae (memLp_fgFun f g ψ).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
        rw [fgFun_eq_mul_inner, norm_mul, norm_smul,
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg g) (norm_nonneg ψ)), mul_comm]
        have hcs : ‖⟪shiftedConjL2 g x, MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ⟫‖ ≤ ‖g‖ * ‖ψ‖ := by
          calc ‖⟪shiftedConjL2 g x, MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ⟫‖
              ≤ ‖shiftedConjL2 g x‖ * ‖MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ‖ := norm_inner_le_norm _ _
            _ = ‖g‖ * ‖ψ‖ := by rw [norm_shiftedConjL2, (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).norm_map]
        exact mul_le_mul_of_nonneg_right hcs (norm_nonneg (f x))
      have hconst : (eLpNorm (fun x : ℝ => (‖g‖ * ‖ψ‖) • (f x : ℂ)) 2 (volume : Measure ℝ)).toReal =
          ‖f‖ * ‖g‖ * ‖ψ‖ := by
        change (eLpNorm ((‖g‖ * ‖ψ‖) • (f : ℝ → ℂ)) 2 (volume : Measure ℝ)).toReal = _
        rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← Lp.norm_def]
        have hnn : 0 ≤ ‖g‖ * ‖ψ‖ := mul_nonneg (norm_nonneg g) (norm_nonneg ψ)
        rw [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg hnn, ENNReal.coe_toReal]
        change (‖g‖ * ‖ψ‖) * ‖f‖ = ‖f‖ * ‖g‖ * ‖ψ‖
        ring
      calc (eLpNorm (fgFun f g ψ) 2 (volume : Measure ℝ)).toReal
          ≤ (eLpNorm (fun x : ℝ => (‖g‖ * ‖ψ‖) • (f x : ℂ)) 2 (volume : Measure ℝ)).toReal :=
            ENNReal.toReal_mono ((Lp.memLp f).const_smul (‖g‖ * ‖ψ‖)).eLpNorm_lt_top.ne hle
        _ = ‖f‖ * ‖g‖ * ‖ψ‖ := hconst)

-- ============================================================
-- Claims 1 and 2 of arXiv:1501.01014v3
-- ============================================================

-- Claim 1: Lemma 2.3 (f(q) g(p) is Hilbert-Schmidt for all f, g ∈ L^2(ℝ))
def claim_1 : Prop :=
  ∀ (f g : Lp ℂ 2 (volume : Measure ℝ)), IsHilbertSchmidt (fgOperator f g)

-- Claim 2: Lemma 3.2 (Explicit evaluation of J_f(x_1, ..., x_L) for f(x) = exp(2π h x)/(2 cosh(π b x)))
def claim_2 : Prop :=
  ∀ (b h : ℝ), 0 < b → |h| < b / 2 →
    ∀ (L : ℕ), 1 ≤ L →
      ∀ (x : Fin L → ℝ), Function.Injective x →
        Real.sin (Real.pi * (L : ℝ) * (1 / 2 - h / b)) ≠ 0 →
        let f : ℝ → ℝ := fun t => Real.exp (2 * Real.pi * h * t) / (2 * Real.cosh (Real.pi * b * t))
        (∫ t : ℝ, ∏ j : Fin L, f (x j + t)) =
          (1 / ((2 : ℝ) ^ L * b * Real.sin (Real.pi * (L : ℝ) * (1 / 2 - h / b)))) *
            ∑ j : Fin L, ∏ k ∈ Finset.univ.erase j,
              Real.exp (2 * Real.pi * h * (x k - x j)) / Real.sinh (Real.pi * b * (x k - x j))

-- ============================================================
-- Proof of Claim 1 (Lemma 2.3)
-- ============================================================

lemma norm_sq_Lp_eq_lintegral (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ x : ℝ, ‖u x‖ₑ ^ 2 ∂volume := by
  have h1 : ∫⁻ x : ℝ, ‖u x‖ₑ ^ (2 : ℝ) ∂volume = (eLpNorm u 2 volume) ^ (2 : ℝ) := by
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2),
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.memLp u).aestronglyMeasurable]
    norm_num
  have h2 : ∫⁻ x : ℝ, ‖u x‖ₑ ^ 2 ∂volume = ∫⁻ x : ℝ, ‖u x‖ₑ ^ (2 : ℝ) ∂volume := by
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.rpow_natCast]
    norm_num
  rw [h2, h1, Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_lt_top.ne, ← ENNReal.rpow_natCast]
  norm_num

lemma lintegral_finset_sum_ae {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) volume) :
    ∫⁻ x : ℝ, ∑ i ∈ s, f i x ∂volume = ∑ i ∈ s, ∫⁻ x : ℝ, f i x ∂volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem prove_claim_1 : claim_1 := by
  intro f g ι b
  classical
  let c : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
    HilbertBasis.ofRepr ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.trans b.repr)
  have hc_apply : ∀ i : ι, c i = MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ (b i) := fun i => by
    change ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.trans b.repr).symm (lp.single 2 i 1) =
      MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ (b.repr.symm (lp.single 2 i 1))
    rfl
  have hnorm_bi : ∀ i : ι, ENNReal.ofReal (‖fgOperator f g (b i)‖ ^ 2) =
      ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 * ‖⟪shiftedConjL2 g x, c i⟫‖ₑ ^ 2 ∂volume := fun i => by
    rw [norm_sq_Lp_eq_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_fgFun f g (b i))] with x hx
    change ‖((memLp_fgFun f g (b i)).toLp (fgFun f g (b i))) x‖ₑ ^ 2 = _
    rw [hx, fgFun_eq_mul_inner, hc_apply i, eNorm_mul, mul_pow]
  have hbessel : ∀ (s : Finset ι) (x : ℝ),
      ∑ i ∈ s, ‖⟪shiftedConjL2 g x, c i⟫‖ₑ ^ 2 ≤ ENNReal.ofReal (‖g‖ ^ 2) := fun s x => by
    have hhs := c.hasSum_inner_mul_inner (shiftedConjL2 g x) (shiftedConjL2 g x)
    have hreal : HasSum (fun i : ι => ‖⟪shiftedConjL2 g x, c i⟫‖ ^ 2) (‖g‖ ^ 2) := by
      have hre := Complex.reCLM.hasSum hhs
      have hlhs : (fun i : ι => Complex.reCLM (⟪shiftedConjL2 g x, c i⟫ * ⟪c i, shiftedConjL2 g x⟫)) =
          fun i : ι => ‖⟪shiftedConjL2 g x, c i⟫‖ ^ 2 := by
        ext i
        rw [← inner_conj_symm (c i) (shiftedConjL2 g x)]
        simp only [Complex.reCLM_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hrhs : Complex.reCLM ⟪shiftedConjL2 g x, shiftedConjL2 g x⟫ = ‖g‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, norm_shiftedConjL2, Complex.reCLM_apply]
        norm_cast
      rwa [hlhs, hrhs] at hre
    have hle_real : ∑ i ∈ s, ‖⟪shiftedConjL2 g x, c i⟫‖ ^ 2 ≤ ‖g‖ ^ 2 :=
      sum_le_hasSum s (fun i _ => sq_nonneg _) hreal
    have hle_enn := ENNReal.ofReal_le_ofReal hle_real
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)] at hle_enn
    refine le_trans ?_ hle_enn
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine summable_of_sum_le (c := ‖f‖ ^ 2 * ‖g‖ ^ 2) (fun i => sq_nonneg _) fun s => ?_
  have hle_enn : ENNReal.ofReal (∑ i ∈ s, ‖fgOperator f g (b i)‖ ^ 2) ≤
      ENNReal.ofReal (‖f‖ ^ 2 * ‖g‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    simp_rw [hnorm_bi]
    have hmeas_i : ∀ i ∈ s, AEMeasurable (fun x : ℝ => ‖f x‖ₑ ^ 2 * ‖⟪shiftedConjL2 g x, c i⟫‖ₑ ^ 2) volume := by
      intro i _
      have hf1 : AEMeasurable (fun x : ℝ => ‖f x‖ₑ) volume := (Lp.memLp f).aestronglyMeasurable.eNorm
      have hg1 : AEMeasurable (fun x : ℝ => ‖⟪shiftedConjL2 g x, c i⟫‖ₑ) volume :=
        (continuous_inner_shiftedConjL2 g (c i)).aestronglyMeasurable.eNorm
      have hf2 : AEMeasurable (fun x : ℝ => ‖f x‖ₑ ^ 2) volume := by
        have h : AEMeasurable (fun x : ℝ => ‖f x‖ₑ * ‖f x‖ₑ) volume := hf1.mul hf1
        simpa only [sq] using h
      have hg2 : AEMeasurable (fun x : ℝ => ‖⟪shiftedConjL2 g x, c i⟫‖ₑ ^ 2) volume := by
        have h : AEMeasurable (fun x : ℝ => ‖⟪shiftedConjL2 g x, c i⟫‖ₑ * ‖⟪shiftedConjL2 g x, c i⟫‖ₑ) volume :=
          hg1.mul hg1
        simpa only [sq] using h
      exact hf2.mul hg2
    rw [← lintegral_finset_sum_ae s hmeas_i]
    calc ∫⁻ x : ℝ, ∑ i ∈ s, ‖f x‖ₑ ^ 2 * ‖⟪shiftedConjL2 g x, c i⟫‖ₑ ^ 2 ∂volume
        = ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 * ∑ i ∈ s, ‖⟪shiftedConjL2 g x, c i⟫‖ₑ ^ 2 ∂volume := by
          refine lintegral_congr fun x => (Finset.mul_sum s _ _).symm
      _ ≤ ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (‖g‖ ^ 2) ∂volume := by
          refine lintegral_mono fun x => ?_
          gcongr
          exact hbessel s x
      _ = (∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ∂volume) * ENNReal.ofReal (‖g‖ ^ 2) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (‖f‖ ^ 2 * ‖g‖ ^ 2) := by
          rw [← norm_sq_Lp_eq_lintegral, ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp hle_enn

-- ============================================================
-- Proof of Claim 2 (Lemma 3.2)
-- ============================================================

lemma setIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    IntegrableOn (fun u => ∑ i ∈ s, f i u) S volume ∧
      ∫ u in S, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in S, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrest := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha_int : IntegrableOn (f a) S volume := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hrest.1, by rw [integral_add ha_int hrest.1, hrest.2]⟩

-- Step 1: Beta integral on (0, ∞): ∫ v in Ioi 0, v ^ (β - 1) / (1 + v) = π / sin(π β) for 0 < β < 1
lemma integral_rpow_div_one_add_Ioi {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    ∫ v in Ioi (0 : ℝ), v ^ (β - 1) / (1 + v) = Real.pi / Real.sin (Real.pi * β) := by
  let φ : ℝ → ℝ := fun t => t / (1 - t)
  have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (1 / (1 - t) ^ 2) (Ioo 0 1) t := fun t ht => by
    have hne : 1 - t ≠ 0 := by linarith [ht.2]
    have hnum : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hfn : ((fun _ : ℝ => (1 : ℝ)) - id) = fun x : ℝ => 1 - x := rfl
      rw [hfn, zero_sub] at hsub
      exact hsub
    have hdt : HasDerivAt φ ((1 * (1 - t) - t * (-1)) / (1 - t) ^ 2) t := hnum.div hden hne
    have hEq : (1 * (1 - t) - t * (-1)) / (1 - t) ^ 2 = 1 / (1 - t) ^ 2 := by ring
    rw [hEq] at hdt
    exact hdt.hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioo 0 1) := by
    intro t1 ht1 t2 ht2 hEq
    dsimp [φ] at hEq
    have h1ne : 1 - t1 ≠ 0 := by linarith [ht1.2]
    have h2ne : 1 - t2 ≠ 0 := by linarith [ht2.2]
    have : t1 * (1 - t2) = t2 * (1 - t1) := by
      field_simp [h1ne, h2ne] at hEq
      linarith
    linarith
  have hφ_img : φ '' Ioo 0 1 = Ioi 0 := by
    ext v
    simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact div_pos ht0 (by linarith)
    · intro hv
      refine ⟨v / (1 + v), ⟨div_pos hv (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      dsimp [φ]
      field_simp [show (1 + v : ℝ) ≠ 0 by linarith]
      ring
  have hcov : ∫ v in Ioi (0 : ℝ), v ^ (β - 1) / (1 + v) =
      ∫ t in Ioo (0 : ℝ) 1, t ^ (β - 1) * (1 - t) ^ ((1 - β) - 1) := by
    rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have habs : |1 / (1 - t) ^ 2| = 1 / (1 - t) ^ 2 := abs_of_pos (by positivity)
    rw [smul_eq_mul, habs]
    dsimp [φ]
    rw [Real.div_rpow ht0.le h1t.le]
    have h1add : 1 + t / (1 - t) = 1 / (1 - t) := by field_simp [h1t.ne']; ring
    rw [h1add]
    have hpow : (1 - t) ^ (β - 1) * (1 - t) ^ (1 - β - 1) = (1 - t) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add h1t]
      congr 1; ring
    have hpow2 : (1 - t) ^ (1 - β - 1) = ((1 - t) ^ (β - 1))⁻¹ * (1 - t)⁻¹ := by
      have hne : (1 - t) ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos h1t _).ne'
      apply mul_left_cancel₀ hne
      rw [hpow, Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [hpow2]
    field_simp [h1t.ne', (Real.rpow_pos_of_pos h1t (β - 1)).ne']
  rw [hcov]
  have hbeta : Complex.betaIntegral (β : ℂ) ((1 - β : ℝ) : ℂ) =
      ((∫ t in Ioo (0 : ℝ) 1, t ^ (β - 1) * (1 - t) ^ ((1 - β) - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    have hof : ∫ t in Ioo (0 : ℝ) 1, ((t ^ (β - 1) * (1 - t) ^ ((1 - β) - 1) : ℝ) : ℂ) =
        ((∫ t in Ioo (0 : ℝ) 1, t ^ (β - 1) * (1 - t) ^ ((1 - β) - 1) : ℝ) : ℂ) :=
      integral_ofReal
    rw [← hof]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1.le
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    change (t : ℂ) ^ ((β : ℂ) - 1) * (1 - (t : ℂ)) ^ (((1 - β : ℝ) : ℂ) - 1) =
      ((t ^ (β - 1) * (1 - t) ^ ((1 - β) - 1) : ℝ) : ℂ)
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0, Complex.ofReal_cpow h1t]
    push_cast
    rfl
  have hgamma := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (show 0 < ((β : ℂ)).re by simpa using h0)
    (show 0 < (((1 - β : ℝ) : ℂ)).re by simpa using sub_pos.mpr h1)
  have hadd : (β : ℂ) + ((1 - β : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [hadd, Complex.Gamma_one, one_mul] at hgamma
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (β : ℂ)
  have hEqC : ((∫ t in Ioo (0 : ℝ) 1, t ^ (β - 1) * (1 - t) ^ ((1 - β) - 1) : ℝ) : ℂ) =
      ((Real.pi / Real.sin (Real.pi * β) : ℝ) : ℂ) := by
    rw [← hbeta, ← hgamma]
    have h1b : ((1 - β : ℝ) : ℂ) = 1 - (β : ℂ) := by push_cast; ring
    rw [h1b, hrefl]
    push_cast
    rfl
  exact Complex.ofReal_injective hEqC

lemma integral_rpow_div_one_add_mul_Ioi {c β : ℝ} (hc : 0 < c) (h0 : 0 < β) (h1 : β < 1) :
    ∫ u in Ioi (0 : ℝ), u ^ (β - 1) / (1 + c * u) =
      c ^ (-β) * (Real.pi / Real.sin (Real.pi * β)) := by
  have himg : (fun u : ℝ => c * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext v
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact mul_pos hc hu
    · intro hv; exact ⟨v / c, div_pos hv hc, mul_div_cancel₀ v hc.ne'⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => c * u) c (Ioi 0) u := fun u _ => by
    simpa using ((hasDerivAt_id u).const_mul c).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => c * u) (Ioi 0) := fun u1 _ u2 _ h => mul_left_cancel₀ hc.ne' h
  have hcov : ∫ v in Ioi (0 : ℝ), v ^ (β - 1) / (1 + v) =
      c ^ β * ∫ u in Ioi (0 : ℝ), u ^ (β - 1) / (1 + c * u) := by
    conv_lhs =>
      rw [← himg,
        integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ))) hderiv hinj
          (fun v : ℝ => v ^ (β - 1) / (1 + v))]
    rw [← integral_const_mul (c ^ β)]
    refine setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun u hu => ?_
    rw [smul_eq_mul, abs_of_pos hc, Real.mul_rpow hc.le (le_of_lt hu)]
    have hcβ : c * c ^ (β - 1) = c ^ β := by
      rw [Real.rpow_sub hc, Real.rpow_one, mul_comm, div_mul_cancel₀ _ hc.ne']
    calc c * (c ^ (β - 1) * u ^ (β - 1) / (1 + c * u))
        = (c * c ^ (β - 1)) * (u ^ (β - 1) / (1 + c * u)) := by ring
      _ = c ^ β * (u ^ (β - 1) / (1 + c * u)) := by rw [hcβ]
  rw [← integral_rpow_div_one_add_Ioi h0 h1, hcov, ← mul_assoc,
    ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]

lemma integrableOn_rpow_div_one_add_mul_Ioi {c β : ℝ} (hc : 0 < c) (h0 : 0 < β) (h1 : β < 1) :
    IntegrableOn (fun u : ℝ => u ^ (β - 1) / (1 + c * u)) (Ioi (0 : ℝ)) volume := by
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [hsplit, integrableOn_union]
  constructor
  · have hint1 : IntegrableOn (fun u : ℝ => u ^ (β - 1)) (Ioc (0 : ℝ) 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (by linarith)).1
    refine hint1.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.div ?_ (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        (fun u hu => by change (1 : ℝ) + c * u ≠ 0; nlinarith [hu.1])
      exact continuousOn_id.rpow_const fun u hu => Or.inl (by change u ≠ 0; linarith [hu.1])
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu => ?_)
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hu.1.le _) (by nlinarith [hu.1]))]
      exact div_le_self (Real.rpow_nonneg hu.1.le _) (by nlinarith [hu.1])
  · have hint2 : IntegrableOn (fun u : ℝ => c⁻¹ * u ^ (β - 2)) (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : β - 2 < -1) (by norm_num : (0 : ℝ) < 1)).const_mul c⁻¹
    refine hint2.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.div ?_ (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        (fun u hu => by change (1 : ℝ) + c * u ≠ 0; nlinarith [hu.out])
      exact continuousOn_id.rpow_const fun u hu => Or.inl (by change u ≠ 0; linarith [hu.out])
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => ?_)
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hu0.le _) (by nlinarith))]
      have hpow : u ^ (β - 1) / u = u ^ (β - 2) := by
        rw [← Real.rpow_sub_one hu0.ne']
        congr 1; ring
      calc u ^ (β - 1) / (1 + c * u)
          ≤ u ^ (β - 1) / (c * u) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hu0.le _) (mul_pos hc hu0) (by linarith)
        _ = c⁻¹ * (u ^ (β - 1) / u) := by ring
        _ = c⁻¹ * u ^ (β - 2) := by rw [hpow]

-- Step 2: Partial fraction identity via Lagrange interpolation of X^m at nodes -1/c_j
lemma partial_fraction_pow {L : ℕ} (c : Fin L → ℝ) (hc_pos : ∀ j, 0 < c j)
    (hc_inj : Function.Injective c) {m : ℕ} (hm : m < L) (u : ℝ) (hu : 0 < u) :
    u ^ m / (∏ k : Fin L, (1 + c k * u)) =
      ∑ j : Fin L, (((-1 : ℝ) / c j) ^ m / (1 + c j * u)) *
        ∏ k ∈ Finset.univ.erase j, (1 / (1 - c k / c j)) := by
  let v : Fin L → ℝ := fun j => -(1 / c j)
  have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin L)) := by
    intro i _ j _ hEq
    have : c i = c j := by
      have hi : c i ≠ 0 := (hc_pos i).ne'
      have hj : c j ≠ 0 := (hc_pos j).ne'
      dsimp [v] at hEq
      field_simp [hi, hj] at hEq
      linarith
    exact hc_inj this
  have hdeg : (Polynomial.X ^ m : Polynomial ℝ).degree < ((Finset.univ : Finset (Fin L)).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hm
  have hlag := Lagrange.eq_interpolate (f := (Polynomial.X ^ m : Polynomial ℝ)) hv_inj hdeg
  have heval := congrArg (Polynomial.evalRingHom u) hlag
  simp only [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
    Lagrange.interpolate_apply, map_sum, map_mul, Polynomial.eval_C, Lagrange.basis,
    Lagrange.basisDivisor, map_prod, map_sub] at heval
  have hprod_ne : ∏ k : Fin L, (1 + c k * u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => by nlinarith [hc_pos k]
  rw [div_eq_iff hprod_ne, heval, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcj : c j ≠ 0 := (hc_pos j).ne'
  have h1j : 1 + c j * u ≠ 0 := by nlinarith [hc_pos j]
  have hsplit : ∏ k : Fin L, (1 + c k * u) = (1 + c j * u) * ∏ k ∈ Finset.univ.erase j, (1 + c k * u) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  rw [hsplit]
  have hfactor : ∀ k ∈ Finset.univ.erase j,
      (v j - v k)⁻¹ * (u - v k) = (1 / (1 - c k / c j)) * (1 + c k * u) := fun k hk => by
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hck : c k ≠ 0 := (hc_pos k).ne'
    have hne : c j - c k ≠ 0 := sub_ne_zero.mpr fun h => hkj (hc_inj h.symm)
    have hne' : -c k + c j ≠ 0 := by intro h0; apply hne; linarith
    have hsub : 1 - c k / c j ≠ 0 := by
      intro h0
      apply hne
      field_simp [hcj] at h0
      linarith
    dsimp [v]
    field_simp [hcj, hck, hsub, hne']
    ring
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
  have hvj : v j = -1 / c j := by dsimp [v]; ring
  rw [hvj]
  set P1 := ∏ k ∈ Finset.univ.erase j, (1 / (1 - c k / c j))
  set P2 := ∏ k ∈ Finset.univ.erase j, (1 + c k * u)
  field_simp [h1j]

theorem prove_claim_2 : claim_2 := by
  intro b h hb hlt L hL x hx hsin f
  have hα0 : 0 < 1 / 2 + h / b := by
    have habs := abs_lt.mp hlt
    have h2 : -1 / 2 < h / b := by rw [lt_div_iff₀ hb]; linarith [habs.1]
    linarith
  have hα1 : 1 / 2 + h / b < 1 := by
    have habs := abs_lt.mp hlt
    have h2 : h / b < 1 / 2 := by rw [div_lt_iff₀ hb]; linarith [habs.2]
    linarith
  let α : ℝ := 1 / 2 + h / b
  let c : Fin L → ℝ := fun j => Real.exp (2 * Real.pi * b * x j)
  have hc_pos : ∀ j, 0 < c j := fun j => Real.exp_pos _
  have hc_inj : Function.Injective c := fun i j hEq => by
    have h1 := Real.exp_injective hEq
    have h2πb : 2 * Real.pi * b ≠ 0 := by positivity
    exact hx (mul_left_cancel₀ h2πb h1)
  have hsub_u : (∫ t : ℝ, ∏ j : Fin L, f (x j + t)) =
      ((∏ j : Fin L, (c j) ^ α) / (2 * Real.pi * b)) *
        ∫ u in Ioi (0 : ℝ), u ^ ((L : ℝ) * α - 1) / (∏ j : Fin L, (1 + c j * u)) := by
    let ψ : ℝ → ℝ := fun t => Real.exp (2 * Real.pi * b * t)
    have hψ_deriv : ∀ t ∈ (Set.univ : Set ℝ),
        HasDerivWithinAt ψ (2 * Real.pi * b * Real.exp (2 * Real.pi * b * t)) Set.univ t := fun t _ => by
      have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * b * s) (2 * Real.pi * b) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * b)
      have h1 : HasDerivAt ψ (Real.exp (2 * Real.pi * b * t) * (2 * Real.pi * b)) t := hlin.exp
      rw [mul_comm] at h1
      exact h1.hasDerivWithinAt
    have hψ_inj : InjOn ψ Set.univ := fun t1 _ t2 _ hEq => by
      have h1 := Real.exp_injective hEq
      exact mul_left_cancel₀ (by positivity : (2 * Real.pi * b : ℝ) ≠ 0) h1
    have hψ_img : ψ '' Set.univ = Ioi (0 : ℝ) := by
      ext u
      simp only [mem_image, mem_univ, true_and, mem_Ioi, ψ]
      constructor
      · rintro ⟨t, rfl⟩; exact Real.exp_pos _
      · intro hu
        refine ⟨Real.log u / (2 * Real.pi * b), ?_⟩
        rw [mul_div_cancel₀ _ (by positivity), Real.exp_log hu]
    rw [← hψ_img, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hψ_deriv hψ_inj,
      setIntegral_univ, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    have hpos_d : 0 < 2 * Real.pi * b * Real.exp (2 * Real.pi * b * t) := by positivity
    rw [smul_eq_mul, abs_of_pos hpos_d]
    have h2πb : 2 * Real.pi * b ≠ 0 := by positivity
    have hprod_f : ∏ j : Fin L, f (x j + t) =
        (∏ j : Fin L, (c j) ^ α) * (ψ t) ^ ((L : ℝ) * α) / (∏ j : Fin L, (1 + c j * ψ t)) := by
      have hf_eq : ∀ j : Fin L, f (x j + t) = (c j) ^ α * (ψ t) ^ α / (1 + c j * ψ t) := fun j => by
        dsimp [f, c, ψ]
        rw [Real.cosh_eq, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
        have he1 : 2 * Real.pi * b * x j * α + 2 * Real.pi * b * t * α =
            2 * Real.pi * h * (x j + t) + Real.pi * b * (x j + t) := by
          dsimp [α]; field_simp [hb.ne']; ring
        have he2 : 2 * Real.pi * b * x j + 2 * Real.pi * b * t =
            2 * (Real.pi * b * (x j + t)) := by ring
        rw [he1, he2]
        have hpos : 0 < Real.exp (Real.pi * b * (x j + t)) := Real.exp_pos _
        rw [Real.exp_add]
        have h2e : 2 * ((Real.exp (Real.pi * b * (x j + t)) + Real.exp (-(Real.pi * b * (x j + t)))) / 2) =
            Real.exp (Real.pi * b * (x j + t)) + (Real.exp (Real.pi * b * (x j + t)))⁻¹ := by
          rw [Real.exp_neg]; ring
        rw [h2e]
        have hsq : Real.exp (2 * (Real.pi * b * (x j + t))) =
            Real.exp (Real.pi * b * (x j + t)) * Real.exp (Real.pi * b * (x j + t)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsq]
        field_simp [hpos.ne']
        ring
      simp_rw [hf_eq, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.exp_pos _).le, mul_comm α (L : ℝ)]
    rw [hprod_f]
    have hpow_u : (ψ t) ^ ((L : ℝ) * α - 1) * (ψ t) = (ψ t) ^ ((L : ℝ) * α) := by
      rw [Real.rpow_sub (Real.exp_pos _), Real.rpow_one, div_mul_cancel₀ _ (Real.exp_pos _).ne']
    have hψt : Real.exp (2 * Real.pi * b * t) = ψ t := rfl
    rw [hψt, ← hpow_u]
    field_simp [h2πb]
  have hLα_pos : 0 < (L : ℝ) * α := mul_pos (Nat.cast_pos.mpr (by omega)) hα0
  have hLα_lt : (L : ℝ) * α < (L : ℝ) :=
    mul_lt_of_lt_one_right (Nat.cast_pos.mpr (by omega)) hα1
  let m : ℕ := ⌊(L : ℝ) * α⌋₊
  have hm_le : (m : ℝ) ≤ (L : ℝ) * α := Nat.floor_le hLα_pos.le
  have hm_lt_L : m < L := by
    have : (m : ℝ) < (L : ℝ) := lt_of_le_of_lt hm_le hLα_lt
    exact_mod_cast this
  let β : ℝ := (L : ℝ) * α - (m : ℝ)
  have hβ_lt1 : β < 1 := by
    have := Nat.lt_floor_add_one ((L : ℝ) * α)
    dsimp [β, m]; linarith
  have hβ_pos : 0 < β := by
    by_contra hle
    have hβ0 : β = 0 := le_antisymm (not_lt.mp hle) (sub_nonneg.mpr hm_le)
    have hLα_eq : (L : ℝ) * α = (m : ℝ) := by dsimp [β] at hβ0; linarith
    have harg : Real.pi * (L : ℝ) * (1 / 2 - h / b) = ((L - m : ℤ) : ℝ) * Real.pi := by
      have : (L : ℝ) * (1 / 2 - h / b) = (L : ℝ) - (L : ℝ) * α := by dsimp [α]; ring
      rw [mul_assoc, this, hLα_eq]
      push_cast; ring
    rw [harg, Real.sin_int_mul_pi] at hsin
    exact hsin rfl
  have hint_u :
      (∫ u in Ioi (0 : ℝ), u ^ ((L : ℝ) * α - 1) / (∏ j : Fin L, (1 + c j * u))) =
        ∑ j : Fin L, (((-1 : ℝ) / c j) ^ m * (∏ k ∈ Finset.univ.erase j, (1 / (1 - c k / c j)))) *
          ((c j) ^ (-β) * (Real.pi / Real.sin (Real.pi * β))) := by
    have hcongr : EqOn (fun u : ℝ => u ^ ((L : ℝ) * α - 1) / (∏ j : Fin L, (1 + c j * u)))
        (fun u : ℝ => ∑ j : Fin L, (((-1 : ℝ) / c j) ^ m *
          (∏ k ∈ Finset.univ.erase j, (1 / (1 - c k / c j)))) * (u ^ (β - 1) / (1 + c j * u)))
        (Ioi (0 : ℝ)) := by
      intro u hu
      dsimp only
      have hpf := partial_fraction_pow c hc_pos hc_inj hm_lt_L u hu
      have hpow : u ^ ((L : ℝ) * α - 1) = u ^ m * u ^ (β - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hu]
        congr 1; dsimp [β]; ring
      rw [hpow, mul_div_right_comm, hpf, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    rw [(setIntegral_finset_sum_aux Finset.univ fun j _ =>
      (integrableOn_rpow_div_one_add_mul_Ioi (hc_pos j) hβ_pos hβ_lt1).const_mul _).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_rpow_div_one_add_mul_Ioi (hc_pos j) hβ_pos hβ_lt1]
  rw [hsub_u, hint_u, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsin_rel : Real.sin (Real.pi * β) = (-1 : ℝ) ^ (L - 1 + m) * Real.sin (Real.pi * (L : ℝ) * (1 / 2 - h / b)) := by
    have harg1 : Real.pi * (L : ℝ) * α = Real.pi * β + (m : ℝ) * Real.pi := by
      dsimp [β]; ring
    have h1 : Real.sin (Real.pi * (L : ℝ) * α) = (-1 : ℝ) ^ m * Real.sin (Real.pi * β) := by
      rw [harg1, Real.sin_add_nat_mul_pi, mul_comm]
    have harg2 : Real.pi * (L : ℝ) * α = (L : ℝ) * Real.pi - Real.pi * (L : ℝ) * (1 / 2 - h / b) := by
      dsimp [α]; ring
    have h2 : Real.sin (Real.pi * (L : ℝ) * α) = (-1 : ℝ) ^ (L - 1) * Real.sin (Real.pi * (L : ℝ) * (1 / 2 - h / b)) := by
      rw [harg2]
      have hL1 : (L : ℝ) = ((L - 1 : ℕ) : ℝ) + 1 := by
        have : L = (L - 1) + 1 := (Nat.sub_add_cancel hL).symm
        exact_mod_cast this
      rw [hL1, add_mul, one_mul, add_sub_assoc, add_comm (((L - 1 : ℕ) : ℝ) * Real.pi),
        Real.sin_add_nat_mul_pi, Real.sin_pi_sub, mul_comm]
    have h3 : (-1 : ℝ) ^ m * Real.sin (Real.pi * β) =
        (-1 : ℝ) ^ (L - 1) * Real.sin (Real.pi * (L : ℝ) * (1 / 2 - h / b)) := by
      rw [← h1, h2]
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    calc Real.sin (Real.pi * β)
        = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * Real.sin (Real.pi * β)) := by rw [← mul_assoc, hsq, one_mul]
      _ = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (L - 1) * Real.sin (Real.pi * (L : ℝ) * (1 / 2 - h / b))) := by rw [h3]
      _ = (-1 : ℝ) ^ (L - 1 + m) * Real.sin (Real.pi * (L : ℝ) * (1 / 2 - h / b)) := by
        rw [← mul_assoc, ← pow_add, add_comm m (L - 1)]
  have hprod_c : (∏ k : Fin L, (c k) ^ α) * (c j) ^ (-(m : ℝ)) * (c j) ^ (-β) =
      ∏ k ∈ Finset.univ.erase j, (c k / c j) ^ α := by
    have hcj_pos := hc_pos j
    have hcj_pow : (c j) ^ (-(m : ℝ)) * (c j) ^ (-β) = (c j) ^ (-((L : ℝ) * α)) := by
      rw [← Real.rpow_add hcj_pos]
      congr 1; dsimp [β]; ring
    rw [mul_assoc, hcj_pow]
    have hsplit : ∏ k : Fin L, (c k) ^ α = (c j) ^ α * ∏ k ∈ Finset.univ.erase j, (c k) ^ α :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
    rw [hsplit]
    have hcard : (Finset.univ.erase j).card = L - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hdiv_prod : ∏ k ∈ Finset.univ.erase j, (c k / c j) ^ α =
        (∏ k ∈ Finset.univ.erase j, (c k) ^ α) * ((c j) ^ (-α)) ^ (L - 1) := by
      have hterm : ∀ k ∈ Finset.univ.erase j, (c k / c j) ^ α = (c k) ^ α * (c j) ^ (-α) := fun k _ => by
        rw [Real.div_rpow (hc_pos k).le hcj_pos.le, Real.rpow_neg hcj_pos.le, div_eq_mul_inv]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    rw [hdiv_prod]
    have hcomb : (c j) ^ α * (c j) ^ (-((L : ℝ) * α)) = ((c j) ^ (-α)) ^ (L - 1) := by
      rw [← Real.rpow_add hcj_pos, ← Real.rpow_natCast, ← Real.rpow_mul hcj_pos.le]
      congr 1
      have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := Nat.cast_sub hL
      rw [hL1]; ring
    calc (c j) ^ α * (∏ k ∈ Finset.univ.erase j, (c k) ^ α) * (c j) ^ (-((L : ℝ) * α))
        = (∏ k ∈ Finset.univ.erase j, (c k) ^ α) * ((c j) ^ α * (c j) ^ (-((L : ℝ) * α))) := by ring
      _ = (∏ k ∈ Finset.univ.erase j, (c k) ^ α) * ((c j) ^ (-α)) ^ (L - 1) := by rw [hcomb]
  have hterm_sinh : ∀ k ∈ Finset.univ.erase j,
      (c k / c j) ^ α * (1 / (1 - c k / c j)) =
      (-1 / 2 : ℝ) * (Real.exp (2 * Real.pi * h * (x k - x j)) / Real.sinh (Real.pi * b * (x k - x j))) := fun k hk => by
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hdiff_ne : x k - x j ≠ 0 := sub_ne_zero.mpr (fun h0 => hkj (hx h0))
    have hsinh_ne : Real.sinh (Real.pi * b * (x k - x j)) ≠ 0 := by
      intro h0
      have h1 : Real.pi * b * (x k - x j) = 0 :=
        Real.sinh_strictMono.injective (by simpa [Real.sinh_zero] using h0)
      exact hdiff_ne ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero Real.pi_ne_zero hb.ne'))
    have hckj : c k / c j = Real.exp (2 * Real.pi * b * (x k - x j)) := by
      dsimp [c]; rw [← Real.exp_sub]; congr 1; ring
    rw [hckj, ← Real.exp_mul, Real.sinh_eq]
    have he1 : 2 * Real.pi * b * (x k - x j) * α =
        2 * Real.pi * h * (x k - x j) + Real.pi * b * (x k - x j) := by
      dsimp [α]; field_simp [hb.ne']; ring
    rw [he1, Real.exp_add]
    have he2 : Real.exp (2 * Real.pi * b * (x k - x j)) =
        Real.exp (Real.pi * b * (x k - x j)) * Real.exp (Real.pi * b * (x k - x j)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hepos : 0 < Real.exp (Real.pi * b * (x k - x j)) := Real.exp_pos _
    have hne1 : 1 - Real.exp (2 * Real.pi * b * (x k - x j)) ≠ 0 := by
      intro h0
      have h1 : Real.exp (2 * Real.pi * b * (x k - x j)) = Real.exp 0 := by
        rw [Real.exp_zero]; linarith
      have h2 := Real.exp_injective h1
      have : 2 * Real.pi * b ≠ 0 := by positivity
      exact hdiff_ne ((mul_eq_zero.mp h2).resolve_left this)
    rw [Real.exp_neg]
    have hsinh_ne' : (Real.exp (Real.pi * b * (x k - x j)) - (Real.exp (Real.pi * b * (x k - x j)))⁻¹) / 2 ≠ 0 := by
      rwa [← Real.exp_neg, ← Real.sinh_eq]
    rw [he2] at hne1 ⊢
    set E := Real.exp (Real.pi * b * (x k - x j))
    have hE2_ne : E ^ 2 - 1 ≠ 0 := by
      intro h0; apply hne1; linarith [sq E]
    have hE_ne : E ≠ 0 := hepos.ne'
    have h1E2 : 1 - E * E = -(E ^ 2 - 1) := by ring
    have hsinh_E : (E - E⁻¹) / 2 = (E ^ 2 - 1) / (2 * E) := by field_simp [hE_ne]
    rw [h1E2, hsinh_E]
    field_simp [hE_ne, hE2_ne]
  have hprod_comb :
      (∏ k ∈ Finset.univ.erase j, (c k / c j) ^ α) *
        (∏ k ∈ Finset.univ.erase j, (1 / (1 - c k / c j))) =
      (-1 : ℝ) ^ (L - 1) / (2 : ℝ) ^ (L - 1) *
        ∏ k ∈ Finset.univ.erase j,
          Real.exp (2 * Real.pi * h * (x k - x j)) / Real.sinh (Real.pi * b * (x k - x j)) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hterm_sinh, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, div_pow]
  have hneg_pow : ((-1 : ℝ) / c j) ^ m = (-1 : ℝ) ^ m * (c j) ^ (-(m : ℝ)) := by
    rw [div_pow, div_eq_mul_inv, Real.rpow_neg (hc_pos j).le, Real.rpow_natCast]
  have h2pow : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ, mul_comm]
  have hsinβ_ne : Real.sin (Real.pi * β) ≠ 0 := by
    rw [hsin_rel]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) hsin
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hb_ne : b ≠ 0 := hb.ne'
  have h2L_ne : (2 : ℝ) ^ (L - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hneg_pow]
  set Pj := ∏ k ∈ Finset.univ.erase j,
      Real.exp (2 * Real.pi * h * (x k - x j)) / Real.sinh (Real.pi * b * (x k - x j))
  calc (∏ k : Fin L, (c k) ^ α) / (2 * Real.pi * b) *
        ((-1 : ℝ) ^ m * (c j) ^ (-(m : ℝ)) * (∏ k ∈ Finset.univ.erase j, 1 / (1 - c k / c j)) *
          ((c j) ^ (-β) * (Real.pi / Real.sin (Real.pi * β))))
      = ((∏ k : Fin L, (c k) ^ α) * (c j) ^ (-(m : ℝ)) * (c j) ^ (-β)) *
          (∏ k ∈ Finset.univ.erase j, 1 / (1 - c k / c j)) *
          ((-1 : ℝ) ^ m * Real.pi / (2 * Real.pi * b * Real.sin (Real.pi * β))) := by ring
    _ = ((∏ k ∈ Finset.univ.erase j, (c k / c j) ^ α) *
          (∏ k ∈ Finset.univ.erase j, 1 / (1 - c k / c j))) *
          ((-1 : ℝ) ^ m * Real.pi / (2 * Real.pi * b * Real.sin (Real.pi * β))) := by rw [hprod_c]
    _ = ((-1 : ℝ) ^ (L - 1) / (2 : ℝ) ^ (L - 1) * Pj) *
          ((-1 : ℝ) ^ m * Real.pi / (2 * Real.pi * b * Real.sin (Real.pi * β))) := by rw [hprod_comb]
    _ = 1 / ((2 : ℝ) ^ L * b * Real.sin (Real.pi * (L : ℝ) * (1 / 2 - h / b))) * Pj := by
      rw [hsin_rel, h2pow, pow_add]
      have hsign_ne : (-1 : ℝ) ^ (L - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hsign_m_ne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      set S := Real.sin (Real.pi * (L : ℝ) * (1 / 2 - h / b))
      field_simp [hpi_ne, hb_ne, hsin, h2L_ne, hsign_ne, hsign_m_ne]

end Audit.A3043
