import Mathlib

set_option autoImplicit false

namespace Audit.A2668

open MeasureTheory

def claim_1 : Prop :=
  ∀ (Ω : Type) [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G H : MeasurableSpace Ω), G ≤ m₀ → H ≤ m₀ →
    ∀ (X Y : Ω → ℝ), Measurable[G] X → Measurable[H] Y →
    ∀ (p q : ℝ), 1 < p → 1 < q → p⁻¹ + q⁻¹ < 1 →
    Integrable (fun ω => |X ω| ^ p) P →
    Integrable (fun ω => |Y ω| ^ q) P →
    |(∫ ω, X ω * Y ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P)| ≤
      8 * ((∫ ω, |X ω| ^ p ∂P) ^ p⁻¹) * ((∫ ω, |Y ω| ^ q ∂P) ^ q⁻¹) *
        (sSup {r : ℝ | ∃ A B : Set Ω, MeasurableSet[G] A ∧ MeasurableSet[H] B ∧
          r = |P.real (A ∩ B) - P.real A * P.real B|}) ^ (1 - p⁻¹ - q⁻¹)

private noncomputable def mixAlpha {Ω : Type} (G H : MeasurableSpace Ω)
    [MeasurableSpace Ω] (P : Measure Ω) : ℝ :=
  sSup {r : ℝ | ∃ A B : Set Ω, MeasurableSet[G] A ∧ MeasurableSet[H] B ∧
    r = |P.real (A ∩ B) - P.real A * P.real B|}

private lemma prob_real_le_one {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 := by
  simpa [Measure.real, measure_univ] using
    ENNReal.toReal_mono (measure_ne_top P Set.univ) (measure_mono (Set.subset_univ s))

private lemma mixSet_bdd {Ω : Type} (G H : MeasurableSpace Ω)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    BddAbove {r : ℝ | ∃ A B : Set Ω, MeasurableSet[G] A ∧ MeasurableSet[H] B ∧
      r = |P.real (A ∩ B) - P.real A * P.real B|} := by
  refine ⟨1, ?_⟩
  rintro r ⟨A, B, -, -, rfl⟩
  have h1 : 0 ≤ P.real (A ∩ B) := ENNReal.toReal_nonneg
  have h2 := prob_real_le_one P (A ∩ B)
  have h3 : 0 ≤ P.real A := ENNReal.toReal_nonneg
  have h4 := prob_real_le_one P A
  have h5 : 0 ≤ P.real B := ENNReal.toReal_nonneg
  have h6 := prob_real_le_one P B
  have h7 := mul_nonneg h3 h5
  have h8 := mul_le_one₀ h4 h5 h6
  rw [abs_le]; constructor <;> linarith

private lemma mixAlpha_nonneg {Ω : Type} (G H : MeasurableSpace Ω)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ mixAlpha G H P := by
  apply le_csSup (mixSet_bdd G H P)
  exact ⟨∅, ∅, @MeasurableSet.empty Ω G, @MeasurableSet.empty Ω H, by simp [Measure.real]⟩

private lemma mixAlpha_le {Ω : Type} (G H : MeasurableSpace Ω)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {A B : Set Ω} (hA : MeasurableSet[G] A) (hB : MeasurableSet[H] B) :
    |P.real (A ∩ B) - P.real A * P.real B| ≤ mixAlpha G H P :=
  le_csSup (mixSet_bdd G H P) ⟨A, B, hA, hB, rfl⟩

private lemma int_abs_eq_two_pos {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {f : Ω → ℝ} (hf : Integrable f P) (h0 : ∫ ω, f ω ∂P = 0)
    {S : Set Ω} (hS : MeasurableSet S) (hSeq : S = {ω | 0 ≤ f ω}) :
    ∫ ω, |f ω| ∂P = 2 * ∫ ω in S, f ω ∂P := by
  have h1 := (integral_add_compl hS hf.abs).symm
  have h2 : (∫ ω in S, f ω ∂P) + ∫ ω in Sᶜ, f ω ∂P = 0 := by rw [integral_add_compl hS hf, h0]
  have h3 : ∫ ω in S, |f ω| ∂P = ∫ ω in S, f ω ∂P :=
    setIntegral_congr_fun hS (fun ω hω => abs_of_nonneg (by rwa [hSeq] at hω))
  have h4 : ∫ ω in Sᶜ, |f ω| ∂P = -∫ ω in Sᶜ, f ω ∂P := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hS.compl (fun ω hω => abs_of_neg (by
      rw [Set.mem_compl_iff, hSeq, Set.mem_setOf_eq, not_le] at hω; exact hω))
  linarith

private lemma int_of_bdd {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)

private lemma memLp_abs_rpow {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {f : Ω → ℝ} (hf : Measurable f) {p : ℝ} (hp : 0 < p)
    (hfp : Integrable (fun ω => |f ω| ^ p) P) :
    MemLp (fun ω => |f ω|) (ENNReal.ofReal p) P := by
  rw [← integrable_norm_rpow_iff hf.abs.aestronglyMeasurable (by simp [hp]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  simpa [Real.norm_eq_abs, abs_abs] using hfp

private lemma int_of_rpow {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {p : ℝ} (hp : 1 < p) (hXp : Integrable (fun ω => |X ω| ^ p) P) : Integrable X P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hXp) hX.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  by_cases h1 : |X ω| ≤ 1
  · linarith [Real.rpow_nonneg (abs_nonneg (X ω)) p]
  · push_neg at h1
    have h2 : |X ω| ≤ |X ω| ^ p := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1.le hp.le
    linarith

private lemma int_rpow_le {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {r q : ℝ} (hr0 : 0 < r) (hrq : r ≤ q) (hYq : Integrable (fun ω => |Y ω| ^ q) P) :
    Integrable (fun ω => |Y ω| ^ r) P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hYq)
    (hY.abs.pow_const r).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
  by_cases h1 : |Y ω| ≤ 1
  · linarith [Real.rpow_le_one (abs_nonneg (Y ω)) h1 hr0.le, Real.rpow_nonneg (abs_nonneg (Y ω)) q]
  · push_neg at h1
    linarith [Real.rpow_le_rpow_of_exponent_le h1.le hrq]

private lemma int_abs_le_Lp {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {p : ℝ} (hp : 1 < p) (hXp : Integrable (fun ω => |X ω| ^ p) P) :
    ∫ ω, |X ω| ∂P ≤ (∫ ω, |X ω| ^ p ∂P) ^ p⁻¹ := by
  have hpq : Real.HolderConjugate p (p / (p - 1)) := Real.holderConjugate_iff.mpr ⟨hp, by
    have hp0 : p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    field_simp; ring⟩
  simpa [Measure.real, measure_univ, one_div] using
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Filter.Eventually.of_forall fun ω => abs_nonneg (X ω))
      (Filter.Eventually.of_forall fun _ => (zero_le_one : (0 : ℝ) ≤ 1))
      (memLp_abs_rpow P hX (by linarith) hXp) (memLp_const (1 : ℝ))

private lemma davydov_ind {Ω : Type} (G H : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hG : G ≤ m₀) (hH : H ≤ m₀) {A : Set Ω} (hA : MeasurableSet[G] A)
    {Y₁ : Ω → ℝ} (hY₁ : Measurable[H] Y₁) {C : ℝ} (hC0 : 0 ≤ C) (hY₁b : ∀ ω, |Y₁ ω| ≤ C) :
    |(∫ ω in A, Y₁ ω ∂P) - P.real A * ∫ ω, Y₁ ω ∂P| ≤ 2 * C * mixAlpha G H P := by
  have hAm : MeasurableSet A := hG A hA
  have hY₁m : Measurable Y₁ := hY₁.mono hH le_rfl
  let f : Ω → ℝ := fun ω => A.indicator (fun _ => (1 : ℝ)) ω - P.real A
  have hf_m : Measurable f := (measurable_const.indicator hAm).sub measurable_const
  have hf_b : ∀ ω, |f ω| ≤ 2 := fun ω => by
    have h1 : |A.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by by_cases h : ω ∈ A <;> simp [h]
    have h2 : |P.real A| ≤ 1 := by
      rw [abs_of_nonneg (show 0 ≤ P.real A from ENNReal.toReal_nonneg)]
      exact prob_real_le_one P A
    linarith [abs_sub (A.indicator (fun _ => (1 : ℝ)) ω) (P.real A)]
  have hf_int := int_of_bdd P hf_m 2 hf_b
  have hY₁_int := int_of_bdd P hY₁m C hY₁b
  have hfY_int : Integrable (f * Y₁) P := int_of_bdd P (hf_m.mul hY₁m) (2 * C) (fun ω => by
    simp only [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hf_b ω) (hY₁b ω) (abs_nonneg _) (by norm_num))
  have hrw : (∫ ω in A, Y₁ ω ∂P) - P.real A * ∫ ω, Y₁ ω ∂P = ∫ ω, (f * Y₁) ω ∂P := by
    have h1 : f * Y₁ = fun ω => A.indicator Y₁ ω - P.real A * Y₁ ω := by
      ext ω; simp only [Pi.mul_apply, f]; by_cases h : ω ∈ A <;> simp [h, sub_mul]
    rw [h1, integral_sub (hY₁_int.indicator hAm) (hY₁_int.const_mul _), integral_indicator hAm, integral_const_mul]
  rw [hrw]
  let U : Ω → ℝ := P[f | H]
  have hU_int : Integrable U P := integrable_condExp
  have hU_H : Measurable[H] U := stronglyMeasurable_condExp.measurable
  have hUY_int : Integrable (fun ω => U ω * Y₁ ω) P :=
    Integrable.mono' (hU_int.norm.const_mul C) ((hU_H.mono hH le_rfl).mul hY₁m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hY₁b ω) (abs_nonneg _))
  have hint_eq : ∫ ω, (f * Y₁) ω ∂P = ∫ ω, U ω * Y₁ ω ∂P := by
    calc ∫ ω, (f * Y₁) ω ∂P = ∫ ω, P[f * Y₁ | H] ω ∂P := (integral_condExp hH).symm
      _ = ∫ ω, U ω * Y₁ ω ∂P := integral_congr_ae
          (condExp_mul_of_stronglyMeasurable_right hY₁.stronglyMeasurable hfY_int hf_int)
  have hf0 : ∫ ω, f ω ∂P = 0 := by
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator hAm) (integrable_const _),
      integral_indicator_const _ hAm, integral_const, smul_eq_mul, smul_eq_mul]
    simp [Measure.real, measure_univ]
  let B : Set Ω := {ω | 0 ≤ U ω}
  have hB_H : MeasurableSet[H] B := hU_H measurableSet_Ici
  have hU_L1 : ∫ ω, |U ω| ∂P = 2 * (P.real (A ∩ B) - P.real A * P.real B) := by
    rw [int_abs_eq_two_pos P hU_int (by rw [integral_condExp hH, hf0]) (hH B hB_H) rfl]
    congr 1; rw [setIntegral_condExp hH hf_int hB_H,
      integral_sub ((integrable_const (1 : ℝ)).indicator hAm).integrableOn (integrable_const _).integrableOn,
      setIntegral_indicator hAm, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      Set.inter_comm B A, mul_one, mul_comm (P.real B)]
  rw [hint_eq]
  have h1 : |∫ ω, U ω * Y₁ ω ∂P| ≤ C * ∫ ω, |U ω| ∂P := calc
    |∫ ω, U ω * Y₁ ω ∂P| ≤ ∫ ω, |U ω * Y₁ ω| ∂P := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => U ω * Y₁ ω)
    _ ≤ ∫ ω, C * |U ω| ∂P := integral_mono hUY_int.abs (hU_int.abs.const_mul C) (fun ω => by
        rw [abs_mul, mul_comm C]; exact mul_le_mul_of_nonneg_left (hY₁b ω) (abs_nonneg _))
    _ = C * ∫ ω, |U ω| ∂P := integral_const_mul C _
  calc |∫ ω, U ω * Y₁ ω ∂P| ≤ C * ∫ ω, |U ω| ∂P := h1
    _ = 2 * C * (P.real (A ∩ B) - P.real A * P.real B) := by rw [hU_L1]; ring
    _ ≤ 2 * C * mixAlpha G H P :=
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (mixAlpha_le G H P hA hB_H)) (by linarith)

private lemma davydov_Lp_Linf {Ω : Type} (G H : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hG : G ≤ m₀) (hH : H ≤ m₀)
    {X Y₁ : Ω → ℝ} (hX : Measurable[G] X) (hY₁ : Measurable[H] Y₁)
    {p : ℝ} (hp : 1 < p) (hXp : Integrable (fun ω => |X ω| ^ p) P)
    {C : ℝ} (hC0 : 0 ≤ C) (hY₁b : ∀ ω, |Y₁ ω| ≤ C) :
    |(∫ ω, X ω * Y₁ ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y₁ ω ∂P)| ≤
      4 * ((∫ ω, |X ω| ^ p ∂P) ^ p⁻¹) * C * (mixAlpha G H P) ^ (1 - p⁻¹) := by
  set α := mixAlpha G H P
  have hα0 : 0 ≤ α := mixAlpha_nonneg G H P
  have hXm : Measurable X := hX.mono hG le_rfl
  have hY₁m : Measurable Y₁ := hY₁.mono hH le_rfl
  have hX_int := int_of_rpow P hXm hp hXp
  have hY₁_int := int_of_bdd P hY₁m C hY₁b
  rcases hC0.eq_or_lt with rfl | hCpos
  · have h0 : ∀ ω, Y₁ ω = 0 := fun ω => abs_nonpos_iff.mp (hY₁b ω); simp [h0]
  let g : Ω → ℝ := fun ω => Y₁ ω - ∫ ω', Y₁ ω' ∂P
  have hg_m : Measurable g := hY₁m.sub measurable_const
  have hEY₁ : |∫ ω, Y₁ ω ∂P| ≤ C := calc
    |∫ ω, Y₁ ω ∂P| ≤ ∫ ω, |Y₁ ω| ∂P := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm Y₁
    _ ≤ ∫ _ω, C ∂P := integral_mono hY₁_int.abs (integrable_const C) hY₁b
    _ = C := by simp [Measure.real, measure_univ]
  have hg_b : ∀ ω, |g ω| ≤ 2 * C := fun ω => by linarith [abs_sub (Y₁ ω) (∫ ω', Y₁ ω' ∂P), hY₁b ω]
  have hg_int := int_of_bdd P hg_m (2 * C) hg_b
  have hXg_int : Integrable (X * g) P := Integrable.mono' (hX_int.norm.const_mul (2 * C))
    (hXm.mul hg_m).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]; rw [mul_comm (2 * C)]
      exact mul_le_mul_of_nonneg_left (hg_b ω) (abs_nonneg _))
  have hXY₁_int : Integrable (fun ω => X ω * Y₁ ω) P := Integrable.mono' (hX_int.norm.const_mul C)
    (hXm.mul hY₁m).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hY₁b ω) (abs_nonneg _))
  have hrw : (∫ ω, X ω * Y₁ ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y₁ ω ∂P) = ∫ ω, (X * g) ω ∂P := by
    have h1 : X * g = fun ω => X ω * Y₁ ω - (∫ ω', Y₁ ω' ∂P) * X ω := by ext ω; simp only [Pi.mul_apply, g]; ring
    rw [h1, integral_sub hXY₁_int (hX_int.const_mul _), integral_const_mul, mul_comm (∫ ω', Y₁ ω' ∂P)]
  rw [hrw]
  let W : Ω → ℝ := P[g | G]
  have hW_int : Integrable W P := integrable_condExp
  have hW_G : Measurable[G] W := stronglyMeasurable_condExp.measurable
  have hW_m : Measurable W := hW_G.mono hG le_rfl
  have hW_ae : ∀ᵐ ω ∂P, |W ω| ≤ 2 * C := by
    have hhi : W ≤ᵐ[P] fun _ => 2 * C := by
      have h := condExp_mono (m := G) hg_int (integrable_const (2 * C))
        (Filter.Eventually.of_forall fun ω => (abs_le.mp (hg_b ω)).2)
      rwa [condExp_const hG] at h
    have hlo : (fun _ => -(2 * C)) ≤ᵐ[P] W := by
      have h := condExp_mono (m := G) (integrable_const (-(2 * C))) hg_int
        (Filter.Eventually.of_forall fun ω => (abs_le.mp (hg_b ω)).1)
      rwa [condExp_const hG] at h
    filter_upwards [hlo, hhi] with ω h1 h2; exact abs_le.mpr ⟨h1, h2⟩
  have hint_eq : ∫ ω, (X * g) ω ∂P = ∫ ω, X ω * W ω ∂P := by
    calc ∫ ω, (X * g) ω ∂P = ∫ ω, P[X * g | G] ω ∂P := (integral_condExp hG).symm
      _ = ∫ ω, X ω * W ω ∂P := integral_congr_ae
          (condExp_mul_of_stronglyMeasurable_left hX.stronglyMeasurable hXg_int hg_int)
  rw [hint_eq]
  set p' : ℝ := p / (p - 1)
  have hp'1 : 1 < p' := by change 1 < p / (p - 1); rw [one_lt_div (by linarith)]; linarith
  have hp'inv : p'⁻¹ = 1 - p⁻¹ := by
    change (p / (p - 1))⁻¹ = 1 - p⁻¹
    have hp0 : p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    field_simp
  have hconj : Real.HolderConjugate p p' := Real.holderConjugate_iff.mpr ⟨hp, by linarith [hp'inv]⟩
  have hW_Lp : MemLp (fun ω => |W ω|) (ENNReal.ofReal p') P :=
    MemLp.of_bound hW_m.abs.aestronglyMeasurable (2 * C)
      (hW_ae.mono fun ω hω => by simpa [Real.norm_eq_abs, abs_abs] using hω)
  have hholder : |∫ ω, X ω * W ω ∂P| ≤ ((∫ ω, |X ω| ^ p ∂P) ^ p⁻¹) * ((∫ ω, |W ω| ^ p' ∂P) ^ p'⁻¹) := by
    calc |∫ ω, X ω * W ω ∂P| ≤ ∫ ω, |X ω * W ω| ∂P := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => X ω * W ω)
      _ = ∫ ω, |X ω| * |W ω| ∂P := by simp_rw [abs_mul]
      _ ≤ ((∫ ω, |X ω| ^ p ∂P) ^ p⁻¹) * ((∫ ω, |W ω| ^ p' ∂P) ^ p'⁻¹) := by
          have hh := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
            (Filter.Eventually.of_forall fun ω => abs_nonneg (X ω))
            (Filter.Eventually.of_forall fun ω => abs_nonneg (W ω))
            (memLp_abs_rpow P hXm (by linarith) hXp) hW_Lp
          simpa only [one_div] using hh
  have hg0 : ∫ ω, g ω ∂P = 0 := by
    rw [integral_sub hY₁_int (integrable_const _), integral_const, smul_eq_mul]; simp [Measure.real, measure_univ]
  let A : Set Ω := {ω | 0 ≤ W ω}
  have hA_G : MeasurableSet[G] A := hW_G measurableSet_Ici
  have hW_L1 : ∫ ω, |W ω| ∂P ≤ 4 * C * α := by
    rw [int_abs_eq_two_pos P hW_int (by rw [integral_condExp hG, hg0]) (hG A hA_G) rfl,
      setIntegral_condExp hG hg_int hA_G,
      integral_sub hY₁_int.integrableOn (integrable_const _).integrableOn, setIntegral_const, smul_eq_mul]
    linarith [le_trans (le_abs_self _) (davydov_ind G H P hG hH hA_G hY₁ hCpos.le hY₁b)]
  have hWp'_int : Integrable (fun ω => |W ω| ^ p') P := by
    have h1 := (integrable_norm_rpow_iff hW_m.abs.aestronglyMeasurable
      (by simp [show 0 < p' by linarith]) ENNReal.ofReal_ne_top).mpr hW_Lp
    rw [ENNReal.toReal_ofReal (by linarith)] at h1; simpa [Real.norm_eq_abs, abs_abs] using h1
  have hWp'_le : ∫ ω, |W ω| ^ p' ∂P ≤ (2 * C) ^ (p' - 1) * (4 * C * α) := calc
    ∫ ω, |W ω| ^ p' ∂P ≤ ∫ ω, (2 * C) ^ (p' - 1) * |W ω| ∂P :=
      integral_mono_ae hWp'_int (hW_int.abs.const_mul _) (hW_ae.mono fun ω hω => by
        dsimp only
        have hs : |W ω| ^ p' = |W ω| ^ (p' - 1) * |W ω| := by
          rcases eq_or_lt_of_le (abs_nonneg (W ω)) with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
          · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
        rw [hs]; exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hω (by linarith)) (abs_nonneg _))
    _ = (2 * C) ^ (p' - 1) * ∫ ω, |W ω| ∂P := integral_const_mul _ _
    _ ≤ (2 * C) ^ (p' - 1) * (4 * C * α) := mul_le_mul_of_nonneg_left hW_L1 (Real.rpow_nonneg (by positivity) _)
  have hWp'_rpow : (∫ ω, |W ω| ^ p' ∂P) ^ p'⁻¹ ≤ 4 * C * α ^ (1 - p⁻¹) := by
    have heq : (2 * C) ^ (p' - 1) * (4 * C * α) = (2 ^ (p' + 1) * C ^ p') * α := by
      have hC_p : C ^ (p' - 1) * C = C ^ p' := by rw [← Real.rpow_add_one hCpos.ne', sub_add_cancel]
      have h2_p : (2 : ℝ) ^ (p' - 1) * 4 = 2 ^ (p' + 1) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [Real.mul_rpow (by norm_num) hCpos.le]
      calc 2 ^ (p' - 1) * C ^ (p' - 1) * (4 * C * α)
          = (2 ^ (p' - 1) * 4) * (C ^ (p' - 1) * C) * α := by ring
        _ = (2 ^ (p' + 1) * C ^ p') * α := by rw [h2_p, hC_p]
    have h1 := Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _)
      (heq ▸ hWp'_le) (show 0 ≤ p'⁻¹ by positivity)
    have h2 : ((2 ^ (p' + 1) * C ^ p') * α) ^ p'⁻¹ = 2 ^ (1 + p'⁻¹) * C * α ^ (1 - p⁻¹) := by
      rw [Real.mul_rpow (by positivity) hα0, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hCpos.le]
      have hp'0 : p' ≠ 0 := by linarith
      rw [show (p' + 1) * p'⁻¹ = 1 + p'⁻¹ by field_simp, mul_inv_cancel₀ hp'0, Real.rpow_one, hp'inv]
    have h3 : (2 : ℝ) ^ (1 + p'⁻¹) ≤ 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [inv_lt_one_of_one_lt₀ hp'1])
    calc (∫ ω, |W ω| ^ p' ∂P) ^ p'⁻¹ ≤ 2 ^ (1 + p'⁻¹) * C * α ^ (1 - p⁻¹) := h2 ▸ h1
      _ ≤ 4 * C * α ^ (1 - p⁻¹) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hCpos.le) (Real.rpow_nonneg hα0 _)
  have hnX : 0 ≤ (∫ ω, |X ω| ^ p ∂P) ^ p⁻¹ :=
    Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _) _
  calc |∫ ω, X ω * W ω ∂P| ≤ ((∫ ω, |X ω| ^ p ∂P) ^ p⁻¹) * ((∫ ω, |W ω| ^ p' ∂P) ^ p'⁻¹) := hholder
    _ ≤ ((∫ ω, |X ω| ^ p ∂P) ^ p⁻¹) * (4 * C * α ^ (1 - p⁻¹)) := mul_le_mul_of_nonneg_left hWp'_rpow hnX
    _ = 4 * ((∫ ω, |X ω| ^ p ∂P) ^ p⁻¹) * C * α ^ (1 - p⁻¹) := by ring

private lemma davydov_main {Ω : Type} (G H : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hG : G ≤ m₀) (hH : H ≤ m₀) (X Y : Ω → ℝ) (hX : Measurable[G] X) (hY : Measurable[H] Y)
    (p q : ℝ) (hp : 1 < p) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ < 1)
    (hXp : Integrable (fun ω => |X ω| ^ p) P) (hYq : Integrable (fun ω => |Y ω| ^ q) P) :
    |(∫ ω, X ω * Y ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P)| ≤
      8 * ((∫ ω, |X ω| ^ p ∂P) ^ p⁻¹) * ((∫ ω, |Y ω| ^ q ∂P) ^ q⁻¹) *
        (mixAlpha G H P) ^ (1 - p⁻¹ - q⁻¹) := by
  set α := mixAlpha G H P
  have hα0 : 0 ≤ α := mixAlpha_nonneg G H P
  have hXm : Measurable X := hX.mono hG le_rfl
  have hYm : Measurable Y := hY.mono hH le_rfl
  have hX_int := int_of_rpow P hXm hp hXp
  have hY_int := int_of_rpow P hYm hq hYq
  set p' : ℝ := p / (p - 1)
  have hp'1 : 1 < p' := by change 1 < p / (p - 1); rw [one_lt_div (by linarith)]; linarith
  have hp'inv : p'⁻¹ = 1 - p⁻¹ := by
    change (p / (p - 1))⁻¹ = 1 - p⁻¹
    have hp0 : p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    field_simp
  have hp'ltq : p' < q := (inv_lt_inv₀ (by linarith) (by linarith)).mp (by linarith)
  have hconj : Real.HolderConjugate p p' := Real.holderConjugate_iff.mpr ⟨hp, by linarith [hp'inv]⟩
  have hYp'_int := int_rpow_le P hYm (by linarith) hp'ltq.le hYq
  have hX_Lp := memLp_abs_rpow P hXm (by linarith) hXp
  have hY_Lp' := memLp_abs_rpow P hYm (by linarith) hYp'_int
  have hXY_int : Integrable (fun ω => X ω * Y ω) P := by
    have hce : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') := by
      rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos (by linarith),
        ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity),
        hp'inv, show p⁻¹ + (1 - p⁻¹) = 1 by ring, ENNReal.ofReal_one]
    exact Integrable.mono' (hX_Lp.integrable_mul hY_Lp') (hXm.mul hYm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_mul]; exact le_rfl)
  set nX : ℝ := (∫ ω, |X ω| ^ p ∂P) ^ p⁻¹
  set nY : ℝ := (∫ ω, |Y ω| ^ q ∂P) ^ q⁻¹
  have hnX0 : 0 ≤ nX := Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _) _
  have hnY0 : 0 ≤ nY := Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _) _
  rcases hnY0.eq_or_lt with hnY_eq | hnY_pos
  · have hYq0 : ∫ ω, |Y ω| ^ q ∂P = 0 := by
      have h0 : nY ^ q = 0 := by rw [← hnY_eq, Real.zero_rpow (by linarith)]
      change ((∫ ω, |Y ω| ^ q ∂P) ^ q⁻¹) ^ q = 0 at h0
      rwa [← Real.rpow_mul (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _),
        inv_mul_cancel₀ (by linarith : q ≠ 0), Real.rpow_one] at h0
    have hYae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg (Y ω)) q) hYq).mp hYq0
    have hY0 : Y =ᵐ[P] 0 := hYae0.mono fun ω hω => by
      simp only [Pi.zero_apply] at hω ⊢; by_contra hne
      linarith [Real.rpow_pos_of_pos (abs_pos.mpr hne) q]
    have hXY0 : (fun ω => X ω * Y ω) =ᵐ[P] 0 := hY0.mono fun ω hω => by simp [hω]
    rw [integral_congr_ae hXY0, integral_congr_ae hY0]
    simp only [Pi.zero_apply, integral_zero, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnX0) hnY0) (Real.rpow_nonneg hα0 _)
  have hmain : ∀ C : ℝ, 0 < C →
      |(∫ ω, X ω * Y ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P)| ≤
        4 * nX * C * α ^ (1 - p⁻¹) + 2 * nX * C ^ (1 - q / p') * nY ^ (q / p') := by
    intro C hCpos
    let S : Set Ω := {ω | |Y ω| ≤ C}
    have hS_H : MeasurableSet[H] S := (continuous_abs.measurable.comp hY) measurableSet_Iic
    have hS_m : MeasurableSet S := hH S hS_H
    let Y₁ : Ω → ℝ := S.indicator Y
    let Y₂ : Ω → ℝ := Sᶜ.indicator Y
    have hY₁_H : Measurable[H] Y₁ := hY.indicator hS_H
    have hY₂_H : Measurable[H] Y₂ := hY.indicator hS_H.compl
    have hY₁_m := hY₁_H.mono hH le_rfl
    have hY₂_m := hY₂_H.mono hH le_rfl
    have hY₁b : ∀ ω, |Y₁ ω| ≤ C := fun ω => by
      by_cases hω : ω ∈ S
      · simp only [Y₁, Set.indicator_of_mem hω]; exact hω
      · simp [Y₁, hω, hCpos.le]
    have hY_sum : ∀ ω, Y ω = Y₁ ω + Y₂ ω := fun ω => by by_cases hω : ω ∈ S <;> simp [Y₁, Y₂, hω]
    have hY₁_int := int_of_bdd P hY₁_m C hY₁b
    have hY₂_int : Integrable Y₂ P := hY_int.indicator hS_m.compl
    have hXY₁_int : Integrable (fun ω => X ω * Y₁ ω) P := Integrable.mono' (hX_int.norm.const_mul C)
      (hXm.mul hY₁_m).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hY₁b ω) (abs_nonneg _))
    have hXY₂_int : Integrable (fun ω => X ω * Y₂ ω) P := by
      rw [show (fun ω => X ω * Y₂ ω) = Sᶜ.indicator (fun ω => X ω * Y ω) by
        ext ω; by_cases hω : ω ∈ Sᶜ <;> simp [Y₂, hω]]
      exact hXY_int.indicator hS_m.compl
    have hsplit : (∫ ω, X ω * Y ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) =
        ((∫ ω, X ω * Y₁ ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y₁ ω ∂P)) +
        ((∫ ω, X ω * Y₂ ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y₂ ω ∂P)) := by
      rw [show (fun ω => X ω * Y ω) = fun ω => X ω * Y₁ ω + X ω * Y₂ ω by
          ext ω; rw [hY_sum ω, mul_add], integral_add hXY₁_int hXY₂_int]
      conv_lhs => rw [show Y = fun ω => Y₁ ω + Y₂ ω from funext hY_sum]
      rw [integral_add hY₁_int hY₂_int]; ring
    have ht1 := davydov_Lp_Linf G H P hG hH hX hY₁_H hp hXp hCpos.le hY₁b
    have hY₂p'_int : Integrable (fun ω => |Y₂ ω| ^ p') P := Integrable.mono' hYp'_int
      (hY₂_m.abs.pow_const p').aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        by_cases hω : ω ∈ Sᶜ
        · simp [Y₂, hω]
        · simp [Y₂, hω, Real.zero_rpow (by linarith : p' ≠ 0), Real.rpow_nonneg (abs_nonneg (Y ω)) p'])
    have ht2h : |(∫ ω, X ω * Y₂ ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y₂ ω ∂P)| ≤
        2 * nX * (∫ ω, |Y₂ ω| ^ p' ∂P) ^ p'⁻¹ := by
      have h1 : |∫ ω, X ω * Y₂ ω ∂P| ≤ nX * (∫ ω, |Y₂ ω| ^ p' ∂P) ^ p'⁻¹ := calc
        |∫ ω, X ω * Y₂ ω ∂P| ≤ ∫ ω, |X ω * Y₂ ω| ∂P := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => X ω * Y₂ ω)
        _ = ∫ ω, |X ω| * |Y₂ ω| ∂P := by simp_rw [abs_mul]
        _ ≤ nX * (∫ ω, |Y₂ ω| ^ p' ∂P) ^ p'⁻¹ := by
            have hh := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
              (Filter.Eventually.of_forall fun ω => abs_nonneg (X ω))
              (Filter.Eventually.of_forall fun ω => abs_nonneg (Y₂ ω))
              hX_Lp (memLp_abs_rpow P hY₂_m (by linarith) hY₂p'_int)
            simpa only [nX, one_div] using hh
      have h2 := le_trans (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm X)
        (int_abs_le_Lp P hXm hp hXp)
      have h3 := le_trans (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm Y₂)
        (int_abs_le_Lp P hY₂_m hp'1 hY₂p'_int)
      have h4 : |(∫ ω, X ω ∂P) * (∫ ω, Y₂ ω ∂P)| ≤ nX * (∫ ω, |Y₂ ω| ^ p' ∂P) ^ p'⁻¹ := by
        rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) hnX0
      linarith [abs_sub (∫ ω, X ω * Y₂ ω ∂P) ((∫ ω, X ω ∂P) * (∫ ω, Y₂ ω ∂P))]
    have htail : ∫ ω, |Y₂ ω| ^ p' ∂P ≤ C ^ (p' - q) * ∫ ω, |Y ω| ^ q ∂P := by
      rw [← integral_const_mul]
      refine integral_mono hY₂p'_int (hYq.const_mul _) (fun ω => ?_)
      by_cases hω : ω ∈ S
      · have hnot : ω ∉ Sᶜ := not_not.mpr hω
        simp only [Y₂, Set.indicator_of_notMem hnot, abs_zero, Real.zero_rpow (by linarith : p' ≠ 0)]
        exact mul_nonneg (Real.rpow_nonneg hCpos.le _) (Real.rpow_nonneg (abs_nonneg _) _)
      · have hgt : C < |Y ω| := not_le.mp hω
        simp only [Y₂, Set.indicator_of_mem (show ω ∈ Sᶜ from hω)]
        rw [show |Y ω| ^ p' = |Y ω| ^ (p' - q) * |Y ω| ^ q by rw [← Real.rpow_add (lt_trans hCpos hgt), sub_add_cancel]]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hCpos hgt.le (by linarith))
          (Real.rpow_nonneg (abs_nonneg _) _)
    have hY₂n : (∫ ω, |Y₂ ω| ^ p' ∂P) ^ p'⁻¹ ≤ C ^ (1 - q / p') * nY ^ (q / p') := by
      have h1 := Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _)
        htail (show 0 ≤ p'⁻¹ by positivity)
      have h2 : (C ^ (p' - q) * ∫ ω, |Y ω| ^ q ∂P) ^ p'⁻¹ = C ^ (1 - q / p') * nY ^ (q / p') := by
        rw [Real.mul_rpow (Real.rpow_nonneg hCpos.le _)
          (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul hCpos.le]
        have : p' ≠ 0 := by linarith
        have : q ≠ 0 := by linarith
        rw [show (p' - q) * p'⁻¹ = 1 - q / p' by field_simp]
        congr 1
        rw [show nY ^ (q / p') = ((∫ ω, |Y ω| ^ q ∂P) ^ q⁻¹) ^ (q / p') from rfl,
          ← Real.rpow_mul (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _)]
        congr 1; field_simp
      exact h2 ▸ h1
    rw [hsplit]
    calc |((∫ ω, X ω * Y₁ ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y₁ ω ∂P)) +
            ((∫ ω, X ω * Y₂ ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y₂ ω ∂P))|
        ≤ |(∫ ω, X ω * Y₁ ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y₁ ω ∂P)| +
          |(∫ ω, X ω * Y₂ ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y₂ ω ∂P)| := abs_add_le _ _
      _ ≤ 4 * nX * C * α ^ (1 - p⁻¹) + 2 * nX * (∫ ω, |Y₂ ω| ^ p' ∂P) ^ p'⁻¹ := add_le_add ht1 ht2h
      _ ≤ 4 * nX * C * α ^ (1 - p⁻¹) + 2 * nX * (C ^ (1 - q / p') * nY ^ (q / p')) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hY₂n (show 0 ≤ 2 * nX by linarith))
      _ = 4 * nX * C * α ^ (1 - p⁻¹) + 2 * nX * C ^ (1 - q / p') * nY ^ (q / p') := by ring
  rcases hα0.eq_or_lt with hα_eq | hα_pos
  · have hαz : α = 0 := hα_eq.symm
    rw [show 8 * nX * nY * α ^ (1 - p⁻¹ - q⁻¹) = 0 by rw [hαz, Real.zero_rpow (by linarith), mul_zero]]
    have hpow0 : α ^ (1 - p⁻¹) = 0 := by rw [hαz, Real.zero_rpow (by rw [← hp'inv]; positivity)]
    have hexp : 1 - q / p' < 0 := by linarith [(one_lt_div (by linarith)).mpr hp'ltq]
    have htend : Filter.Tendsto (fun C : ℝ => (2 * nX * nY ^ (q / p')) * C ^ (1 - q / p')) Filter.atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - q / p'))).const_mul (2 * nX * nY ^ (q / p'))
    exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun C hC => by
      have h1 := hmain C (by linarith); rw [hpow0, mul_zero, zero_add] at h1; linarith⟩)
  · let C : ℝ := nY * α ^ (-q⁻¹)
    have h1 := hmain C (mul_pos hnY_pos (Real.rpow_pos_of_pos hα_pos _))
    have ht1 : 4 * nX * C * α ^ (1 - p⁻¹) = 4 * nX * nY * α ^ (1 - p⁻¹ - q⁻¹) := by
      dsimp [C]; rw [show 4 * nX * (nY * α ^ (-q⁻¹)) * α ^ (1 - p⁻¹) =
        4 * nX * nY * (α ^ (-q⁻¹) * α ^ (1 - p⁻¹)) by ring, ← Real.rpow_add hα_pos]
      congr 2; ring
    have ht2 : 2 * nX * C ^ (1 - q / p') * nY ^ (q / p') = 2 * nX * nY * α ^ (1 - p⁻¹ - q⁻¹) := by
      dsimp [C]; rw [Real.mul_rpow hnY_pos.le (Real.rpow_nonneg hα_pos.le _), ← Real.rpow_mul hα_pos.le]
      have : q ≠ 0 := by linarith
      have : p' ≠ 0 := by linarith
      rw [show -q⁻¹ * (1 - q / p') = 1 - p⁻¹ - q⁻¹ by rw [← hp'inv]; field_simp; ring]
      calc 2 * nX * (nY ^ (1 - q / p') * α ^ (1 - p⁻¹ - q⁻¹)) * nY ^ (q / p')
          = 2 * nX * (nY ^ (1 - q / p') * nY ^ (q / p')) * α ^ (1 - p⁻¹ - q⁻¹) := by ring
        _ = 2 * nX * nY * α ^ (1 - p⁻¹ - q⁻¹) := by
            rw [← Real.rpow_add hnY_pos, sub_add_cancel, Real.rpow_one]
    rw [ht1, ht2] at h1
    linarith [mul_nonneg (mul_nonneg hnX0 hnY_pos.le) (Real.rpow_nonneg hα_pos.le (1 - p⁻¹ - q⁻¹))]

theorem prove_claim_1 : claim_1 := by
  intro Ω m₀ P hP G H hG hH X Y hX hY p q hp hq hpq hXp hYq
  exact @davydov_main Ω G H m₀ P hP hG hH X Y hX hY p q hp hq hpq hXp hYq

end Audit.A2668
