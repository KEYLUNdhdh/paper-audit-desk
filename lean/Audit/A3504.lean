import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504

open MeasureTheory ProbabilityTheory

-- Core probability and fairness definitions for arXiv:1610.02413v1

def HasPosAY {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Fin 2) : Prop :=
  ∀ a y : Fin 2, 0 < (μ {ω | A ω = a ∧ Y ω = y}).toReal

noncomputable def condProbAY {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Fin 2) (E : Set Ω) (a y : Fin 2) : ℝ :=
  (μ (E ∩ {ω | A ω = a ∧ Y ω = y})).toReal / (μ {ω | A ω = a ∧ Y ω = y}).toReal

def SatisfiesEqualizedOdds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Yhat A Y : Ω → Fin 2) : Prop :=
  ∀ y y' a : Fin 2,
    (μ {ω | Yhat ω = y' ∧ A ω = a ∧ Y ω = y}).toReal * (μ {ω | Y ω = y}).toReal =
    (μ {ω | Yhat ω = y' ∧ Y ω = y}).toReal * (μ {ω | A ω = a ∧ Y ω = y}).toReal

def SatisfiesEqualOpportunity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Yhat A Y : Ω → Fin 2) : Prop :=
  condProbAY μ A Y {ω | Yhat ω = 1} 0 1 = condProbAY μ A Y {ω | Yhat ω = 1} 1 1

noncomputable def gammaA {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y Yhat : Ω → Fin 2) (a : Fin 2) : ℝ × ℝ :=
  (condProbAY μ A Y {ω | Yhat ω = 1} a 0, condProbAY μ A Y {ω | Yhat ω = 1} a 1)

noncomputable def polytopePa {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y Yhat : Ω → Fin 2) (a : Fin 2) : Set (ℝ × ℝ) :=
  convexHull ℝ {(0, 0), gammaA μ A Y Yhat a, gammaA μ A Y (fun ω => 1 - Yhat ω) a, (1, 1)}

def IsDerivedFromBin {Ω XType : Type*} [MeasurableSpace Ω] [MeasurableSpace XType]
    (μ : Measure Ω) (X : Ω → XType) (Y A Yhat Ytilde : Ω → Fin 2) : Prop :=
  ∀ (S : Set XType), MeasurableSet S → ∀ (yt yh a y : Fin 2),
    (μ {ω | Ytilde ω = yt ∧ X ω ∈ S ∧ Y ω = y ∧ Yhat ω = yh ∧ A ω = a}).toReal *
      (μ {ω | Yhat ω = yh ∧ A ω = a}).toReal =
    (μ {ω | Ytilde ω = yt ∧ Yhat ω = yh ∧ A ω = a}).toReal *
      (μ {ω | X ω ∈ S ∧ Y ω = y ∧ Yhat ω = yh ∧ A ω = a}).toReal

noncomputable def expectedLoss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℓ : Fin 2 → Fin 2 → ℝ) (Ytilde Y : Ω → Fin 2) : ℝ :=
  ∑ y' : Fin 2, ∑ y : Fin 2, ℓ y' y * (μ {ω | Ytilde ω = y' ∧ Y ω = y}).toReal

-- Lemma 4.2 (lem:gamma)
def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Yhat A Y : Ω → Fin 2),
    Measurable Yhat → Measurable A → Measurable Y → HasPosAY μ A Y →
    (SatisfiesEqualizedOdds μ Yhat A Y ↔ gammaA μ A Y Yhat 0 = gammaA μ A Y Yhat 1) ∧
    (SatisfiesEqualOpportunity μ Yhat A Y ↔ (gammaA μ A Y Yhat 0).2 = (gammaA μ A Y Yhat 1).2)

-- Lemma 4.3 (lem:derived)
def claim_2 : Prop :=
  ∀ (Ω XType : Type) [MeasurableSpace Ω] [MeasurableSpace XType]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → XType) (Y A Yhat Ytilde : Ω → Fin 2),
    Measurable X → Measurable Y → Measurable A → Measurable Yhat → Measurable Ytilde →
    HasPosAY μ A Y →
    (IsDerivedFromBin μ X Y A Yhat Ytilde ↔
      ∀ a : Fin 2, gammaA μ A Y Ytilde a ∈ polytopePa μ A Y Yhat a)

lemma measure_toReal_split_fin2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → Fin 2) (hf : Measurable f)
    {s : Set Ω} (hs : MeasurableSet s) :
    (μ s).toReal = (μ ({ω | f ω = 0} ∩ s)).toReal + (μ ({ω | f ω = 1} ∩ s)).toReal := by
  have h1 : MeasurableSet ({ω | f ω = 1} ∩ s) := (hf (measurableSet_singleton 1)).inter hs
  have hdisj : Disjoint ({ω | f ω = 0} ∩ s) ({ω | f ω = 1} ∩ s) := by
    rw [Set.disjoint_left]; intro ω hω0 hω1
    have h01 : (0 : Fin 2) = 1 := hω0.1.symm.trans hω1.1
    exact absurd h01 (by decide)
  have hunion : s = ({ω | f ω = 0} ∩ s) ∪ ({ω | f ω = 1} ∩ s) := by
    ext ω; constructor
    · intro hω
      rcases (show f ω = 0 ∨ f ω = 1 by omega) with h | h
      · exact Or.inl ⟨h, hω⟩
      · exact Or.inr ⟨h, hω⟩
    · rintro (⟨_, hω⟩ | ⟨_, hω⟩) <;> exact hω
  conv_lhs => rw [hunion]
  rw [measure_union hdisj h1, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]

lemma binary_cond_indep_iff (p00 p01 p10 p11 : ℝ)
    (h0 : 0 < p00 + p10) (h1 : 0 < p01 + p11) :
    (p00 * ((p00 + p10) + (p01 + p11)) = (p00 + p01) * (p00 + p10) ∧
     p01 * ((p00 + p10) + (p01 + p11)) = (p00 + p01) * (p01 + p11) ∧
     p10 * ((p00 + p10) + (p01 + p11)) = (p10 + p11) * (p00 + p10) ∧
     p11 * ((p00 + p10) + (p01 + p11)) = (p10 + p11) * (p01 + p11)) ↔
    p10 / (p00 + p10) = p11 / (p01 + p11) := by
  have hdiv : p10 / (p00 + p10) = p11 / (p01 + p11) ↔
      p10 * (p01 + p11) = p11 * (p00 + p10) := by
    grind
  have halg1 : p10 * (p01 + p11) = p11 * (p00 + p10) ↔ p10 * p01 = p11 * p00 := by
    grind
  have halg2 : p10 * p01 = p11 * p00 →
      (p00 * ((p00 + p10) + (p01 + p11)) = (p00 + p01) * (p00 + p10) ∧
       p01 * ((p00 + p10) + (p01 + p11)) = (p00 + p01) * (p01 + p11) ∧
       p10 * ((p00 + p10) + (p01 + p11)) = (p10 + p11) * (p00 + p10) ∧
       p11 * ((p00 + p10) + (p01 + p11)) = (p10 + p11) * (p01 + p11)) := by
    grind
  have halg3 : p10 * ((p00 + p10) + (p01 + p11)) = (p10 + p11) * (p00 + p10) →
      p10 * p01 = p11 * p00 := by
    grind
  tauto

-- Proof of Lemma 4.2
theorem prove_claim_1 : claim_1 := by
  intro Ω _ μ _ Yhat A Y hYh hA hY hpos
  constructor
  · have h_part_a : ∀ y : Fin 2,
        (μ {ω | Y ω = y}).toReal =
          (μ {ω | A ω = 0 ∧ Y ω = y}).toReal + (μ {ω | A ω = 1 ∧ Y ω = y}).toReal := by
      intro y
      simpa [Set.preimage, Set.inter_def] using measure_toReal_split_fin2 μ A hA (hY (measurableSet_singleton y))
    have h_part_ya : ∀ y y' : Fin 2,
        (μ {ω | Yhat ω = y' ∧ Y ω = y}).toReal =
          (μ {ω | Yhat ω = y' ∧ A ω = 0 ∧ Y ω = y}).toReal +
          (μ {ω | Yhat ω = y' ∧ A ω = 1 ∧ Y ω = y}).toReal := by
      intro y y'
      have hs : MeasurableSet {ω | Yhat ω = y' ∧ Y ω = y} :=
        (hYh (measurableSet_singleton y')).inter (hY (measurableSet_singleton y))
      have h := measure_toReal_split_fin2 μ A hA hs
      convert h using 2 <;> congr 2 <;> ext ω <;> simp [and_left_comm]
    have h_part_yh : ∀ a y : Fin 2,
        (μ {ω | A ω = a ∧ Y ω = y}).toReal =
          (μ {ω | Yhat ω = 0 ∧ A ω = a ∧ Y ω = y}).toReal +
          (μ {ω | Yhat ω = 1 ∧ A ω = a ∧ Y ω = y}).toReal := by
      intro a y
      have hs : MeasurableSet {ω | A ω = a ∧ Y ω = y} :=
        (hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton y))
      simpa [Set.inter_def] using measure_toReal_split_fin2 μ Yhat hYh hs
    have h_iff_y : ∀ y : Fin 2,
        (∀ y' a : Fin 2,
          (μ {ω | Yhat ω = y' ∧ A ω = a ∧ Y ω = y}).toReal * (μ {ω | Y ω = y}).toReal =
          (μ {ω | Yhat ω = y' ∧ Y ω = y}).toReal * (μ {ω | A ω = a ∧ Y ω = y}).toReal) ↔
        condProbAY μ A Y {ω | Yhat ω = 1} 0 y = condProbAY μ A Y {ω | Yhat ω = 1} 1 y := by
      intro y
      have h0 : 0 < (μ {ω | Yhat ω = 0 ∧ A ω = 0 ∧ Y ω = y}).toReal +
          (μ {ω | Yhat ω = 1 ∧ A ω = 0 ∧ Y ω = y}).toReal := by
        rw [← h_part_yh 0 y]; exact hpos 0 y
      have h1 : 0 < (μ {ω | Yhat ω = 0 ∧ A ω = 1 ∧ Y ω = y}).toReal +
          (μ {ω | Yhat ω = 1 ∧ A ω = 1 ∧ Y ω = y}).toReal := by
        rw [← h_part_yh 1 y]; exact hpos 1 y
      have hbi := binary_cond_indep_iff
        (μ {ω | Yhat ω = 0 ∧ A ω = 0 ∧ Y ω = y}).toReal
        (μ {ω | Yhat ω = 0 ∧ A ω = 1 ∧ Y ω = y}).toReal
        (μ {ω | Yhat ω = 1 ∧ A ω = 0 ∧ Y ω = y}).toReal
        (μ {ω | Yhat ω = 1 ∧ A ω = 1 ∧ Y ω = y}).toReal h0 h1
      simp only [Fin.forall_fin_two, h_part_a, h_part_ya, h_part_yh, condProbAY] at hbi ⊢
      have heq0 : {ω | Yhat ω = 1} ∩ {ω | A ω = 0 ∧ Y ω = y} =
          {ω | Yhat ω = 1 ∧ A ω = 0 ∧ Y ω = y} := by ext ω; simp
      have heq1 : {ω | Yhat ω = 1} ∩ {ω | A ω = 1 ∧ Y ω = y} =
          {ω | Yhat ω = 1 ∧ A ω = 1 ∧ Y ω = y} := by ext ω; simp
      rw [heq0, heq1]
      tauto
    simp only [SatisfiesEqualizedOdds, gammaA, Prod.ext_iff]
    rw [Fin.forall_fin_two]
    exact ⟨fun ⟨h0, h1⟩ => ⟨(h_iff_y 0).mp h0, (h_iff_y 1).mp h1⟩,
           fun ⟨h0, h1⟩ => ⟨(h_iff_y 0).mpr h0, (h_iff_y 1).mpr h1⟩⟩
  · rfl

lemma uniform_count_toReal {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (p : Ω → Prop) [DecidablePred p] :
    (((Fintype.card Ω : ENNReal)⁻¹ • (Measure.count : Measure Ω)) {ω | p ω}).toReal =
      ((Finset.univ.filter p).card : ℝ) / (Fintype.card Ω : ℝ) := by
  have h1 : (Measure.count : Measure Ω) {ω | p ω} = (Finset.univ.filter p).card := by
    rw [Measure.count_apply_finite _ (Set.toFinite _)]
    have hfin : (Set.toFinite {ω | p ω}).toFinset = Finset.univ.filter p := by
      ext ω; simp
    rw [hfin]
  rw [smul_apply, smul_eq_mul, h1, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]

lemma uniform_count_isProb {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (hcard : 0 < Fintype.card Ω) :
    IsProbabilityMeasure ((Fintype.card Ω : ENNReal)⁻¹ • (Measure.count : Measure Ω)) := by
  constructor
  rw [smul_apply, smul_eq_mul, Measure.count_apply_finite Set.univ (Set.toFinite _)]
  have hfin : (Set.toFinite (Set.univ : Set Ω)).toFinset = Finset.univ := by ext ω; simp
  rw [hfin, Finset.card_univ]
  have hne0 : (Fintype.card Ω : ENNReal) ≠ 0 := by exact_mod_cast hcard.ne'
  exact ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _)

-- Refutation of Lemma 4.3 (lem:derived)
theorem refute_claim_2 : ¬ claim_2 := by
  intro hclaim
  let Ω := Fin 2 × Fin 2 × Fin 2
  let μ : Measure Ω := (Fintype.card Ω : ENNReal)⁻¹ • Measure.count
  have : IsProbabilityMeasure μ := uniform_count_isProb (by decide)
  let X : Ω → Fin 2 := fun ω => ω.2.2
  let Y : Ω → Fin 2 := fun ω => ω.1
  let A : Ω → Fin 2 := fun ω => ω.2.1
  let Yhat : Ω → Fin 2 := fun ω => ω.1
  let Ytilde : Ω → Fin 2 := fun ω => ω.2.2
  have hpos : HasPosAY μ A Y := by
    intro a y
    change 0 < (μ {ω | ω.2.1 = a ∧ ω.1 = y}).toReal
    rw [uniform_count_toReal]
    have hc : (Finset.univ.filter fun ω : Ω => ω.2.1 = a ∧ ω.1 = y).card = 2 := by
      fin_cases a <;> fin_cases y <;> decide
    have htot : Fintype.card Ω = 8 := by decide
    rw [hc, htot]; norm_num
  have hiff := hclaim Ω (Fin 2) μ X Y A Yhat Ytilde
    (measurable_of_countable _) (measurable_of_countable _)
    (measurable_of_countable _) (measurable_of_countable _)
    (measurable_of_countable _) hpos
  have hmem : ∀ a : Fin 2, gammaA μ A Y Ytilde a ∈ polytopePa μ A Y Yhat a := by
    intro a
    have hgt : gammaA μ A Y Ytilde a = ((1 : ℝ) / 2, (1 : ℝ) / 2) := by
      simp only [gammaA, condProbAY, Set.inter_def, Set.mem_ofPred_eq, Prod.mk.injEq]
      constructor
      · change (μ {ω | ω.2.2 = 1 ∧ ω.2.1 = a ∧ ω.1 = 0}).toReal /
               (μ {ω | ω.2.1 = a ∧ ω.1 = 0}).toReal = 1 / 2
        rw [uniform_count_toReal, uniform_count_toReal]
        have h1 : (Finset.univ.filter fun ω : Ω => ω.2.2 = 1 ∧ ω.2.1 = a ∧ ω.1 = 0).card = 1 := by
          fin_cases a <;> decide
        have h2 : (Finset.univ.filter fun ω : Ω => ω.2.1 = a ∧ ω.1 = 0).card = 2 := by
          fin_cases a <;> decide
        have htot : Fintype.card Ω = 8 := by decide
        rw [h1, h2, htot]; norm_num
      · change (μ {ω | ω.2.2 = 1 ∧ ω.2.1 = a ∧ ω.1 = 1}).toReal /
               (μ {ω | ω.2.1 = a ∧ ω.1 = 1}).toReal = 1 / 2
        rw [uniform_count_toReal, uniform_count_toReal]
        have h1 : (Finset.univ.filter fun ω : Ω => ω.2.2 = 1 ∧ ω.2.1 = a ∧ ω.1 = 1).card = 1 := by
          fin_cases a <;> decide
        have h2 : (Finset.univ.filter fun ω : Ω => ω.2.1 = a ∧ ω.1 = 1).card = 2 := by
          fin_cases a <;> decide
        have htot : Fintype.card Ω = 8 := by decide
        rw [h1, h2, htot]; norm_num
    rw [hgt, polytopePa]
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ
        {(0, 0), gammaA μ A Y Yhat a, gammaA μ A Y (fun ω => 1 - Yhat ω) a, (1, 1)} :=
      subset_convexHull ℝ _ (by simp)
    have h1 : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ
        {(0, 0), gammaA μ A Y Yhat a, gammaA μ A Y (fun ω => 1 - Yhat ω) a, (1, 1)} :=
      subset_convexHull ℝ _ (by simp)
    have hconv := convex_convexHull ℝ
      {(0, 0), gammaA μ A Y Yhat a, gammaA μ A Y (fun ω => 1 - Yhat ω) a, (1, 1)}
    have hcomb := hconv h0 h1 (a := (1 : ℝ) / 2) (b := (1 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num)
    convert hcomb using 1
    ext <;> norm_num
  have hder : IsDerivedFromBin μ X Y A Yhat Ytilde := hiff.mpr hmem
  have hbad := hder {1} (measurableSet_singleton 1) 1 1 0 1
  simp only [Set.mem_singleton_iff] at hbad
  change (μ {ω | ω.2.2 = 1 ∧ ω.2.2 = 1 ∧ ω.1 = 1 ∧ ω.1 = 1 ∧ ω.2.1 = 0}).toReal *
         (μ {ω | ω.1 = 1 ∧ ω.2.1 = 0}).toReal =
         (μ {ω | ω.2.2 = 1 ∧ ω.1 = 1 ∧ ω.2.1 = 0}).toReal *
         (μ {ω | ω.2.2 = 1 ∧ ω.1 = 1 ∧ ω.1 = 1 ∧ ω.2.1 = 0}).toReal at hbad
  rw [uniform_count_toReal, uniform_count_toReal,
      uniform_count_toReal, uniform_count_toReal] at hbad
  have c1 : (Finset.univ.filter fun ω : Ω => ω.2.2 = 1 ∧ ω.2.2 = 1 ∧ ω.1 = 1 ∧ ω.1 = 1 ∧ ω.2.1 = 0).card = 1 := by decide
  have c2 : (Finset.univ.filter fun ω : Ω => ω.1 = 1 ∧ ω.2.1 = 0).card = 2 := by decide
  have c3 : (Finset.univ.filter fun ω : Ω => ω.2.2 = 1 ∧ ω.1 = 1 ∧ ω.2.1 = 0).card = 1 := by decide
  have c4 : (Finset.univ.filter fun ω : Ω => ω.2.2 = 1 ∧ ω.1 = 1 ∧ ω.1 = 1 ∧ ω.2.1 = 0).card = 1 := by decide
  have htot : Fintype.card Ω = 8 := by decide
  rw [c1, c2, c3, c4, htot] at hbad
  norm_num at hbad

-- Proposition 4.4 (prop:opt-binary) definitions
noncomputable def jointDistBin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Yhat A Y : Ω → Fin 2) (yh a y : Fin 2) : ℝ :=
  (μ {ω | Yhat ω = yh ∧ A ω = a ∧ Y ω = y}).toReal

noncomputable def lpGamma (J : Fin 2 → Fin 2 → Fin 2 → ℝ) (p : Fin 2 × Fin 2 → ℝ) (a : Fin 2) : ℝ × ℝ :=
  ((p (0, a) * J 0 a 0 + p (1, a) * J 1 a 0) / (J 0 a 0 + J 1 a 0),
   (p (0, a) * J 0 a 1 + p (1, a) * J 1 a 1) / (J 0 a 1 + J 1 a 1))

noncomputable def lpObj (J : Fin 2 → Fin 2 → Fin 2 → ℝ) (ℓ : Fin 2 → Fin 2 → ℝ)
    (p : Fin 2 × Fin 2 → ℝ) : ℝ :=
  ∑ yh : Fin 2, ∑ a : Fin 2, ∑ y : Fin 2,
    J yh a y * (p (yh, a) * ℓ 1 y + (1 - p (yh, a)) * ℓ 0 y)

def lpFeasible (J : Fin 2 → Fin 2 → Fin 2 → ℝ) : Set (Fin 2 × Fin 2 → ℝ) :=
  {p | (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ lpGamma J p 0 = lpGamma J p 1}

-- Proposition 4.4 (prop:opt-binary)
def claim_3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Yhat A Y : Ω → Fin 2) (ℓ : Fin 2 → Fin 2 → ℝ),
    Measurable Yhat → Measurable A → Measurable Y → HasPosAY μ A Y →
    let J := jointDistBin μ Yhat A Y
    (∃ (c0 : ℝ) (c : Fin 2 × Fin 2 → ℝ), ∀ p, lpObj J ℓ p = c0 + ∑ i : Fin 2 × Fin 2, c i * p i) ∧
    (∃ (Aeq : Fin 2 → Fin 2 × Fin 2 → ℝ),
      ∀ p, lpGamma J p 0 = lpGamma J p 1 ↔ ∀ y : Fin 2, ∑ i : Fin 2 × Fin 2, Aeq y i * p i = 0) ∧
    (∃ pstar ∈ lpFeasible J, ∀ p ∈ lpFeasible J, lpObj J ℓ pstar ≤ lpObj J ℓ p) ∧
    (∀ pstar ∈ lpFeasible J, (∀ p ∈ lpFeasible J, lpObj J ℓ pstar ≤ lpObj J ℓ p) →
      (∀ a : Fin 2, lpGamma J pstar a ∈ polytopePa μ A Y Yhat a) ∧
      (∀ (Ytilde : Ω → Fin 2), Measurable Ytilde →
        (∀ a : Fin 2, gammaA μ A Y Ytilde a ∈ polytopePa μ A Y Yhat a) →
        SatisfiesEqualizedOdds μ Ytilde A Y →
        lpObj J ℓ pstar ≤ expectedLoss μ ℓ Ytilde Y))

lemma convexHull_quad_iff (g x : ℝ × ℝ) :
    x ∈ convexHull ℝ ({(0, 0), g, (1 - g.1, 1 - g.2), (1, 1)} : Set (ℝ × ℝ)) ↔
      ∃ p0 p1 : ℝ, 0 ≤ p0 ∧ p0 ≤ 1 ∧ 0 ≤ p1 ∧ p1 ≤ 1 ∧
        x = (p0 * (1 - g.1) + p1 * g.1, p0 * (1 - g.2) + p1 * g.2) := by
  constructor
  · intro hx
    let S : Set (ℝ × ℝ) :=
      {z | ∃ p0 p1 : ℝ, 0 ≤ p0 ∧ p0 ≤ 1 ∧ 0 ≤ p1 ∧ p1 ≤ 1 ∧
        z = (p0 * (1 - g.1) + p1 * g.1, p0 * (1 - g.2) + p1 * g.2)}
    have hS_conv : Convex ℝ S := by
      intro z1 hz1 z2 hz2 a b ha hb hab
      rcases hz1 with ⟨p0, p1, hp0, hp01, hp1, hp11, rfl⟩
      rcases hz2 with ⟨q0, q1, hq0, hq01, hq1, hq11, rfl⟩
      refine ⟨a * p0 + b * q0, a * p1 + b * q1, ?_, ?_, ?_, ?_, ?_⟩
      · nlinarith [sq_nonneg (a + b)]
      · nlinarith [sq_nonneg (a + b)]
      · nlinarith [sq_nonneg (a - b)]
      · nlinarith [sq_nonneg (a - b)]
      · ext <;> simp <;> ring
    have hsub : ({(0, 0), g, (1 - g.1, 1 - g.2), (1, 1)} : Set (ℝ × ℝ)) ⊆ S := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by ext <;> ring⟩
      · exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by ext <;> ring⟩
      · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by ext <;> ring⟩
      · exact ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by ext <;> ring⟩
    exact convexHull_min hsub hS_conv hx
  · rintro ⟨p0, p1, hp0, hp01, hp1, hp11, rfl⟩
    have hconv := convex_convexHull ℝ ({(0, 0), g, (1 - g.1, 1 - g.2), (1, 1)} : Set (ℝ × ℝ))
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ ({(0, 0), g, (1 - g.1, 1 - g.2), (1, 1)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have h10 : g ∈ convexHull ℝ ({(0, 0), g, (1 - g.1, 1 - g.2), (1, 1)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have h01 : (1 - g.1, 1 - g.2) ∈ convexHull ℝ ({(0, 0), g, (1 - g.1, 1 - g.2), (1, 1)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have h11 : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ ({(0, 0), g, (1 - g.1, 1 - g.2), (1, 1)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hseg1 := hconv h00 h10 (a := 1 - p1) (b := p1) (by linarith) hp1 (by ring)
    have hseg2 := hconv h01 h11 (a := 1 - p1) (b := p1) (by linarith) hp1 (by ring)
    have hfinal := hconv hseg1 hseg2 (a := 1 - p0) (b := p0) (by linarith) hp0 (by ring)
    convert hfinal using 1
    ext <;> simp <;> ring

lemma gammaA_one_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A Y Yhat : Ω → Fin 2) (hA : Measurable A) (hY : Measurable Y) (hYh : Measurable Yhat)
    (hpos : HasPosAY μ A Y) (a : Fin 2) :
    gammaA μ A Y (fun ω => 1 - Yhat ω) a =
      (1 - (gammaA μ A Y Yhat a).1, 1 - (gammaA μ A Y Yhat a).2) := by
  have hcoord : ∀ y : Fin 2,
      condProbAY μ A Y {ω | 1 - Yhat ω = 1} a y = 1 - condProbAY μ A Y {ω | Yhat ω = 1} a y := by
    intro y
    have hs : MeasurableSet {ω | A ω = a ∧ Y ω = y} :=
      (hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton y))
    have hsplit := measure_toReal_split_fin2 μ Yhat hYh hs
    have hset : {ω | 1 - Yhat ω = 1} ∩ {ω | A ω = a ∧ Y ω = y} =
        {ω | Yhat ω = 0} ∩ {ω | A ω = a ∧ Y ω = y} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;> omega
    have hden : (μ {ω | A ω = a ∧ Y ω = y}).toReal ≠ 0 := (hpos a y).ne'
    simp only [condProbAY, hset]
    field_simp [hden]
    linarith
  ext
  · exact hcoord 0
  · exact hcoord 1

lemma lpGamma_eq_comb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Yhat A Y : Ω → Fin 2) (hYh : Measurable Yhat) (hA : Measurable A) (hY : Measurable Y)
    (hpos : HasPosAY μ A Y) (p : Fin 2 × Fin 2 → ℝ) (a : Fin 2) :
    lpGamma (jointDistBin μ Yhat A Y) p a =
      (p (0, a) * (1 - (gammaA μ A Y Yhat a).1) + p (1, a) * (gammaA μ A Y Yhat a).1,
       p (0, a) * (1 - (gammaA μ A Y Yhat a).2) + p (1, a) * (gammaA μ A Y Yhat a).2) := by
  have hcoord : ∀ y : Fin 2,
      (p (0, a) * jointDistBin μ Yhat A Y 0 a y + p (1, a) * jointDistBin μ Yhat A Y 1 a y) /
        (jointDistBin μ Yhat A Y 0 a y + jointDistBin μ Yhat A Y 1 a y) =
      p (0, a) * (1 - condProbAY μ A Y {ω | Yhat ω = 1} a y) +
        p (1, a) * condProbAY μ A Y {ω | Yhat ω = 1} a y := by
    intro y
    have hs : MeasurableSet {ω | A ω = a ∧ Y ω = y} :=
      (hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton y))
    have hsplit := measure_toReal_split_fin2 μ Yhat hYh hs
    have h0 : {ω | Yhat ω = 0} ∩ {ω | A ω = a ∧ Y ω = y} = {ω | Yhat ω = 0 ∧ A ω = a ∧ Y ω = y} := by
      ext ω; simp
    have h1 : {ω | Yhat ω = 1} ∩ {ω | A ω = a ∧ Y ω = y} = {ω | Yhat ω = 1 ∧ A ω = a ∧ Y ω = y} := by
      ext ω; simp
    rw [h0, h1] at hsplit
    have hden : (μ {ω | A ω = a ∧ Y ω = y}).toReal ≠ 0 := (hpos a y).ne'
    simp only [jointDistBin, condProbAY, h1]
    rw [← hsplit]
    field_simp [hden]
    grind
  ext
  · exact hcoord 0
  · exact hcoord 1

-- Proof of Proposition 4.4 (prop:opt-binary)
theorem prove_claim_3 : claim_3 := by
  intro Ω _ μ _ Yhat A Y ℓ hYh hA hY hpos
  dsimp only
  set J := jointDistBin μ Yhat A Y
  have hJsum : ∀ a y : Fin 2, J 0 a y + J 1 a y = (μ {ω | A ω = a ∧ Y ω = y}).toReal := by
    intro a y
    have hs : MeasurableSet {ω | A ω = a ∧ Y ω = y} :=
      (hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton y))
    have hsplit := measure_toReal_split_fin2 μ Yhat hYh hs
    have h0 : {ω | Yhat ω = 0} ∩ {ω | A ω = a ∧ Y ω = y} = {ω | Yhat ω = 0 ∧ A ω = a ∧ Y ω = y} := by
      ext ω; simp
    have h1 : {ω | Yhat ω = 1} ∩ {ω | A ω = a ∧ Y ω = y} = {ω | Yhat ω = 1 ∧ A ω = a ∧ Y ω = y} := by
      ext ω; simp
    rw [h0, h1] at hsplit
    exact hsplit.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨∑ yh : Fin 2, ∑ a : Fin 2, ∑ y : Fin 2, J yh a y * ℓ 0 y,
            fun i => ∑ y : Fin 2, J i.1 i.2 y * (ℓ 1 y - ℓ 0 y), ?_⟩
    intro p
    simp only [lpObj, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  · refine ⟨fun y i =>
      if i.2 = 0 then J i.1 0 y / (J 0 0 y + J 1 0 y)
      else -(J i.1 1 y / (J 0 1 y + J 1 1 y)), ?_⟩
    intro p
    simp only [lpGamma, Prod.ext_iff, Fin.forall_fin_two, Fintype.sum_prod_type, Fin.sum_univ_two,
      ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> grind
  · have hne : (lpFeasible J).Nonempty := by
      refine ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [lpGamma]
    have hbox : IsCompact {p : Fin 2 × Fin 2 → ℝ | ∀ i, 0 ≤ p i ∧ p i ≤ 1} := by
      have heq : {p : Fin 2 × Fin 2 → ℝ | ∀ i, 0 ≤ p i ∧ p i ≤ 1} =
          Set.univ.pi (fun _ : Fin 2 × Fin 2 => Set.Icc (0 : ℝ) 1) := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
      rw [heq]
      exact isCompact_univ_pi (fun _ => isCompact_Icc)
    have hcont_g : ∀ a : Fin 2, Continuous (fun p : Fin 2 × Fin 2 → ℝ => lpGamma J p a) := by
      intro a
      unfold lpGamma
      fun_prop
    have hclosed : IsClosed {p : Fin 2 × Fin 2 → ℝ | lpGamma J p 0 = lpGamma J p 1} :=
      isClosed_eq (hcont_g 0) (hcont_g 1)
    have hcomp : IsCompact (lpFeasible J) := hbox.inter_right hclosed
    have hcont_obj : Continuous (lpObj J ℓ) := by
      unfold lpObj
      fun_prop
    rcases hcomp.exists_isMinOn hne hcont_obj.continuousOn with ⟨pstar, hpstar, hmin⟩
    exact ⟨pstar, hpstar, fun p hp => hmin hp⟩
  · intro pstar hpstar hmin
    constructor
    · intro a
      rw [polytopePa, gammaA_one_sub μ A Y Yhat hA hY hYh hpos a, convexHull_quad_iff]
      exact ⟨pstar (0, a), pstar (1, a), (hpstar.1 (0, a)).1, (hpstar.1 (0, a)).2,
        (hpstar.1 (1, a)).1, (hpstar.1 (1, a)).2, lpGamma_eq_comb μ Yhat A Y hYh hA hY hpos pstar a⟩
    · intro Ytilde hYt hmem heo
      have hparam : ∀ a : Fin 2, ∃ p0 p1 : ℝ, 0 ≤ p0 ∧ p0 ≤ 1 ∧ 0 ≤ p1 ∧ p1 ≤ 1 ∧
          gammaA μ A Y Ytilde a =
            (p0 * (1 - (gammaA μ A Y Yhat a).1) + p1 * (gammaA μ A Y Yhat a).1,
             p0 * (1 - (gammaA μ A Y Yhat a).2) + p1 * (gammaA μ A Y Yhat a).2) := by
        intro a
        have hm := hmem a
        rw [polytopePa, gammaA_one_sub μ A Y Yhat hA hY hYh hpos a, convexHull_quad_iff] at hm
        exact hm
      rcases hparam 0 with ⟨p00, p10, hp00, hp001, hp10, hp101, hg0⟩
      rcases hparam 1 with ⟨p01, p11, hp01, hp011, hp11, hp111, hg1⟩
      let p : Fin 2 × Fin 2 → ℝ := fun i =>
        match i.1, i.2 with
        | 0, 0 => p00
        | 1, 0 => p10
        | 0, 1 => p01
        | 1, 1 => p11
      have hlp_eq : ∀ a : Fin 2, lpGamma J p a = gammaA μ A Y Ytilde a := by
        intro a
        rw [lpGamma_eq_comb μ Yhat A Y hYh hA hY hpos p a]
        fin_cases a
        · exact hg0.symm
        · exact hg1.symm
      have hp_feas : p ∈ lpFeasible J := by
        constructor
        · intro i
          rcases i with ⟨i1, i2⟩
          fin_cases i1 <;> fin_cases i2 <;> exact ⟨by assumption, by assumption⟩
        · rw [hlp_eq 0, hlp_eq 1]
          exact ((prove_claim_1 Ω μ Ytilde A Y hYt hA hY hpos).1).mp heo
      have hobj_eq : lpObj J ℓ p = expectedLoss μ ℓ Ytilde Y := by
        have hpart_a_yt : ∀ y' y : Fin 2,
            (μ {ω | Ytilde ω = y' ∧ Y ω = y}).toReal =
              (μ {ω | Ytilde ω = y' ∧ A ω = 0 ∧ Y ω = y}).toReal +
              (μ {ω | Ytilde ω = y' ∧ A ω = 1 ∧ Y ω = y}).toReal := by
          intro y' y
          have hs : MeasurableSet {ω | Ytilde ω = y' ∧ Y ω = y} :=
            (hYt (measurableSet_singleton y')).inter (hY (measurableSet_singleton y))
          have h := measure_toReal_split_fin2 μ A hA hs
          convert h using 2 <;> congr 2 <;> ext ω <;> simp [and_left_comm]
        have hpart_yt : ∀ a y : Fin 2,
            (μ {ω | A ω = a ∧ Y ω = y}).toReal =
              (μ {ω | Ytilde ω = 0 ∧ A ω = a ∧ Y ω = y}).toReal +
              (μ {ω | Ytilde ω = 1 ∧ A ω = a ∧ Y ω = y}).toReal := by
          intro a y
          have hs : MeasurableSet {ω | A ω = a ∧ Y ω = y} :=
            (hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton y))
          simpa [Set.inter_def] using measure_toReal_split_fin2 μ Ytilde hYt hs
        have hterm : ∀ a y : Fin 2,
            J 0 a y * (p (0, a) * ℓ 1 y + (1 - p (0, a)) * ℓ 0 y) +
            J 1 a y * (p (1, a) * ℓ 1 y + (1 - p (1, a)) * ℓ 0 y) =
            ℓ 0 y * (μ {ω | Ytilde ω = 0 ∧ A ω = a ∧ Y ω = y}).toReal +
            ℓ 1 y * (μ {ω | Ytilde ω = 1 ∧ A ω = a ∧ Y ω = y}).toReal := by
          intro a y
          have hga := hlp_eq a
          have hg_y : (p (0, a) * J 0 a y + p (1, a) * J 1 a y) / (J 0 a y + J 1 a y) =
              (μ {ω | Ytilde ω = 1 ∧ A ω = a ∧ Y ω = y}).toReal /
                (μ {ω | A ω = a ∧ Y ω = y}).toReal := by
            rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
            · have hf := congrArg Prod.fst hga
              simpa only [lpGamma, gammaA, condProbAY, Set.inter_def, Set.mem_ofPred_eq] using hf
            · have hs := congrArg Prod.snd hga
              simpa only [lpGamma, gammaA, condProbAY, Set.inter_def, Set.mem_ofPred_eq] using hs
          rw [hJsum a y] at hg_y
          have hden : (μ {ω | A ω = a ∧ Y ω = y}).toReal ≠ 0 := (hpos a y).ne'
          have hnum : p (0, a) * J 0 a y + p (1, a) * J 1 a y =
              (μ {ω | Ytilde ω = 1 ∧ A ω = a ∧ Y ω = y}).toReal := by
            field_simp [hden] at hg_y; linarith
          have hnum0 : (1 - p (0, a)) * J 0 a y + (1 - p (1, a)) * J 1 a y =
              (μ {ω | Ytilde ω = 0 ∧ A ω = a ∧ Y ω = y}).toReal := by
            linarith [hJsum a y, hpart_yt a y]
          linear_combination ℓ 1 y * hnum + ℓ 0 y * hnum0
        simp only [lpObj, expectedLoss, Fin.sum_univ_two, hpart_a_yt]
        linarith [hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1]
      rw [← hobj_eq]
      exact hmin p hp_feas

-- Section 5 definitions (Bayes optimal predictors, randomized predictors, conditional Kolmogorov distance)

def IsValidPred {XType : Type*} [MeasurableSpace XType] (f : XType → Fin 2 → ℝ) : Prop :=
  Measurable (Function.uncurry f) ∧ ∀ x a, 0 ≤ f x a ∧ f x a ≤ 1

def IsValidOmegaPred {Ω : Type*} [MeasurableSpace Ω] (p : Ω → ℝ) : Prop :=
  Measurable p ∧ ∀ ω, 0 ≤ p ω ∧ p ω ≤ 1

noncomputable def omegaPredJoint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Fin 2) (p : Ω → ℝ) (y' a y : Fin 2) : ℝ :=
  if y' = 1 then ∫ ω in {ω | A ω = a ∧ Y ω = y}, p ω ∂μ
  else ∫ ω in {ω | A ω = a ∧ Y ω = y}, (1 - p ω) ∂μ

noncomputable def predJoint {Ω XType : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → XType) (A Y : Ω → Fin 2) (f : XType → Fin 2 → ℝ) :
    Fin 2 → Fin 2 → Fin 2 → ℝ :=
  omegaPredJoint μ A Y (fun ω => f (X ω) (A ω))

def jointLoss (ℓ : Fin 2 → Fin 2 → ℝ) (J : Fin 2 → Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ y' : Fin 2, ∑ a : Fin 2, ∑ y : Fin 2, ℓ y' y * J y' a y

noncomputable def omegaPredLoss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Fin 2) (ℓ : Fin 2 → Fin 2 → ℝ) (p : Ω → ℝ) : ℝ :=
  jointLoss ℓ (omegaPredJoint μ A Y p)

noncomputable def predLoss {Ω XType : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → XType) (A Y : Ω → Fin 2)
    (ℓ : Fin 2 → Fin 2 → ℝ) (f : XType → Fin 2 → ℝ) : ℝ :=
  jointLoss ℓ (predJoint μ X A Y f)

def omegaPredEqualizedOdds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Fin 2) (p : Ω → ℝ) : Prop :=
  ∀ y : Fin 2,
    omegaPredJoint μ A Y p 1 0 y / (μ {ω | A ω = 0 ∧ Y ω = y}).toReal =
    omegaPredJoint μ A Y p 1 1 y / (μ {ω | A ω = 1 ∧ Y ω = y}).toReal

def omegaPredEqualOpportunity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Fin 2) (p : Ω → ℝ) : Prop :=
  omegaPredJoint μ A Y p 1 0 1 / (μ {ω | A ω = 0 ∧ Y ω = 1}).toReal =
  omegaPredJoint μ A Y p 1 1 1 / (μ {ω | A ω = 1 ∧ Y ω = 1}).toReal

def IsBayesOptReg {Ω XType : Type*} [MeasurableSpace Ω] [MeasurableSpace XType]
    (μ : Measure Ω) (X : Ω → XType) (A Y : Ω → Fin 2) (R : XType → Fin 2 → ℝ) : Prop :=
  IsValidPred R ∧
  ∀ (h : XType → Fin 2 → ℝ), IsValidPred h → ∀ a : Fin 2,
    ∫ ω in {ω | A ω = a ∧ Y ω = 1}, h (X ω) a ∂μ =
      ∫ ω in {ω | A ω = a}, h (X ω) a * R (X ω) a ∂μ

def IsDerivedFromReg {XType : Type*} [MeasurableSpace XType]
    (R f : XType → Fin 2 → ℝ) : Prop :=
  ∃ g : ℝ → Fin 2 → ℝ, IsValidPred g ∧ ∀ x a, f x a = g (R x a) a

def IsDerivedFromScore {Ω : Type*} [MeasurableSpace Ω]
    (Rhat : Ω → ℝ) (A : Ω → Fin 2) (p : Ω → ℝ) : Prop :=
  ∃ g : ℝ → Fin 2 → ℝ, IsValidPred g ∧ ∀ ω, p ω = g (Rhat ω) (A ω)

noncomputable def condKolmogorovDist {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Fin 2) (R R' : Ω → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 2 × Fin 2 =>
    sSup ((fun t : ℝ =>
      |condProbAY μ A Y {ω | t < R ω} p.1 p.2 -
       condProbAY μ A Y {ω | t < R' ω} p.1 p.2|) '' Set.Icc (0 : ℝ) 1))

noncomputable def rocCurve {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y : Ω → Fin 2) (R : Ω → ℝ) (a : Fin 2) (t : ℝ) : ℝ × ℝ :=
  (condProbAY μ A Y {ω | t < R ω} a 0, condProbAY μ A Y {ω | t < R ω} a 1)

-- Proposition 5.2 (prop:oblivious-optimal)
def claim_4 : Prop :=
  ∀ (Ω XType : Type) [MeasurableSpace Ω] [MeasurableSpace XType]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → XType) (A Y : Ω → Fin 2) (R : XType → Fin 2 → ℝ)
    (ℓ : Fin 2 → Fin 2 → ℝ) (C : (Fin 2 → Fin 2 → Fin 2 → ℝ) → Prop),
    Measurable X → Measurable A → Measurable Y → HasPosAY μ A Y →
    IsBayesOptReg μ X A Y R →
    ∃ fstar : XType → Fin 2 → ℝ,
      IsValidPred fstar ∧ IsDerivedFromReg R fstar ∧
      C (predJoint μ X A Y fstar) ∧
      ∀ f : XType → Fin 2 → ℝ, IsValidPred f → C (predJoint μ X A Y f) →
        predLoss μ X A Y ℓ fstar ≤ predLoss μ X A Y ℓ f

-- Lemma 5.5 (lem:pythagoras)
def claim_6 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A Y : Ω → Fin 2) (R R' : Ω → ℝ),
    Measurable A → Measurable Y → Measurable R → Measurable R' →
    HasPosAY μ A Y →
    (∀ ω, R ω ∈ Set.Icc (0 : ℝ) 1) → (∀ ω, R' ω ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (a : Fin 2) (p : ℝ × ℝ), (∃ t : ℝ, p = rocCurve μ A Y R a t) →
      ∃ q : ℝ × ℝ, (∃ t' : ℝ, q = rocCurve μ A Y R' a t') ∧
        Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) ≤
          Real.sqrt 2 * condKolmogorovDist μ A Y R R'

-- Theorem 5.6 (thm:near-optimality)
def claim_7 : Prop :=
  ∀ (Ω XType : Type) [MeasurableSpace Ω] [MeasurableSpace XType]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → XType) (A Y : Ω → Fin 2) (R : XType → Fin 2 → ℝ)
    (Rhat : Ω → ℝ) (ℓ : Fin 2 → Fin 2 → ℝ),
    Measurable X → Measurable A → Measurable Y → HasPosAY μ A Y →
    IsBayesOptReg μ X A Y R →
    Measurable Rhat → (∀ ω, Rhat ω ∈ Set.Icc (0 : ℝ) 1) →
    (∃ M : ℝ, ∀ y' y : Fin 2, |ℓ y' y| ≤ M) →
    (∃ (Ystar : XType → Fin 2 → ℝ) (Yhat : Ω → ℝ),
      IsValidPred Ystar ∧ omegaPredEqualizedOdds μ A Y (fun ω => Ystar (X ω) (A ω)) ∧
      (∀ f : XType → Fin 2 → ℝ, IsValidPred f →
        omegaPredEqualizedOdds μ A Y (fun ω => f (X ω) (A ω)) →
        predLoss μ X A Y ℓ Ystar ≤ predLoss μ X A Y ℓ f) ∧
      IsValidOmegaPred Yhat ∧ IsDerivedFromScore Rhat A Yhat ∧
      omegaPredEqualizedOdds μ A Y Yhat ∧
      omegaPredLoss μ A Y ℓ Yhat ≤
        predLoss μ X A Y ℓ Ystar +
          2 * Real.sqrt 2 * condKolmogorovDist μ A Y Rhat (fun ω => R (X ω) (A ω))) ∧
    (∃ (Ystar : XType → Fin 2 → ℝ) (Yhat : Ω → ℝ),
      IsValidPred Ystar ∧ omegaPredEqualOpportunity μ A Y (fun ω => Ystar (X ω) (A ω)) ∧
      (∀ f : XType → Fin 2 → ℝ, IsValidPred f →
        omegaPredEqualOpportunity μ A Y (fun ω => f (X ω) (A ω)) →
        predLoss μ X A Y ℓ Ystar ≤ predLoss μ X A Y ℓ f) ∧
      IsValidOmegaPred Yhat ∧ IsDerivedFromScore Rhat A Yhat ∧
      omegaPredEqualOpportunity μ A Y Yhat ∧
      omegaPredLoss μ A Y ℓ Yhat ≤
        predLoss μ X A Y ℓ Ystar +
          2 * Real.sqrt 2 * condKolmogorovDist μ A Y Rhat (fun ω => R (X ω) (A ω)))

-- Helper: setIntegral over a singleton under uniform counting measure
lemma uniform_setIntegral_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (ω0 : Ω) (g : Ω → ℝ) :
    ∫ ω in ({ω0} : Set Ω), g ω ∂(((Fintype.card Ω : ENNReal)⁻¹ • (Measure.count : Measure Ω))) =
      (Fintype.card Ω : ℝ)⁻¹ * g ω0 := by
  rw [MeasureTheory.integral_singleton, Measure.real, smul_apply, Measure.count_singleton]
  simp [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

lemma uniform_setIntegral_pair {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (hcard : 0 < Fintype.card Ω) {ω0 ω1 : Ω} (hne : ω0 ≠ ω1) (g : Ω → ℝ) :
    ∫ ω in ({ω0, ω1} : Set Ω), g ω ∂(((Fintype.card Ω : ENNReal)⁻¹ • (Measure.count : Measure Ω))) =
      (Fintype.card Ω : ℝ)⁻¹ * g ω0 + (Fintype.card Ω : ℝ)⁻¹ * g ω1 := by
  have : IsProbabilityMeasure ((Fintype.card Ω : ENNReal)⁻¹ • (Measure.count : Measure Ω)) :=
    uniform_count_isProb hcard
  have hdisj : Disjoint ({ω0} : Set Ω) {ω1} := Set.disjoint_singleton.mpr hne
  have h1 : IntegrableOn g {ω0} ((Fintype.card Ω : ENNReal)⁻¹ • Measure.count) :=
    (Integrable.of_finite).integrableOn
  have h2 : IntegrableOn g {ω1} ((Fintype.card Ω : ENNReal)⁻¹ • Measure.count) :=
    (Integrable.of_finite).integrableOn
  have hunion : ({ω0, ω1} : Set Ω) = {ω0} ∪ {ω1} := by ext x; simp [or_comm]
  rw [hunion, setIntegral_union hdisj (measurableSet_singleton ω1) h1 h2,
    uniform_setIntegral_singleton, uniform_setIntegral_singleton]

-- Refutation of Proposition 5.2 (prop:oblivious-optimal)
theorem refute_claim_4 : ¬ claim_4 := by
  intro hclaim
  let Ω := Fin 2 × Fin 2
  let μ : Measure Ω := (Fintype.card Ω : ENNReal)⁻¹ • Measure.count
  have : IsProbabilityMeasure μ := uniform_count_isProb (by decide)
  let X : Ω → Fin 2 := fun ω => ω.1
  let A : Ω → Fin 2 := fun ω => ω.2
  let Y : Ω → Fin 2 := fun ω => ω.1
  let R : Fin 2 → Fin 2 → ℝ := fun x _ => if x = 1 then 1 else 0
  let ℓ : Fin 2 → Fin 2 → ℝ := fun y' y => if y' = y then 0 else 1
  let C : (Fin 2 → Fin 2 → Fin 2 → ℝ) → Prop := fun J => 0 < J 1 0 0 + J 1 1 0
  have hpos : HasPosAY μ A Y := by
    intro a y
    change 0 < (μ {ω | ω.2 = a ∧ ω.1 = y}).toReal
    rw [uniform_count_toReal]
    have hc : (Finset.univ.filter fun ω : Ω => ω.2 = a ∧ ω.1 = y).card = 1 := by
      fin_cases a <;> fin_cases y <;> decide
    have htot : Fintype.card Ω = 4 := by decide
    rw [hc, htot]; norm_num
  have hcell : ∀ a y : Fin 2, {ω : Ω | A ω = a ∧ Y ω = y} = {(y, a)} := by
    intro a y; ext ⟨y', a'⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; exact ⟨fun ⟨h1, h2⟩ => Prod.ext h2 h1, fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  have hAset : ∀ a : Fin 2, {ω : Ω | A ω = a} = {(0, a), (1, a)} := by
    intro a; ext ⟨y', a'⟩; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro ha
      rcases (show y' = 0 ∨ y' = 1 by omega) with rfl | rfl
      · exact Or.inl (Prod.ext rfl ha)
      · exact Or.inr (Prod.ext rfl ha)
    · rintro (h | h) <;> cases h <;> rfl
  have hBayes : IsBayesOptReg μ X A Y R := by
    refine ⟨⟨measurable_of_countable _, fun x _ => by dsimp [R]; split_ifs <;> norm_num⟩, ?_⟩
    intro h _ a
    have hne : ((0 : Fin 2), a) ≠ (1, a) := by
      intro heq
      have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst heq
      exact absurd h01 (by decide)
    rw [hcell a 1, hAset a, uniform_setIntegral_singleton,
      uniform_setIntegral_pair (by decide) hne]
    simp [X, R, Ω]
  rcases hclaim Ω (Fin 2) μ X A Y R ℓ C
    (measurable_of_countable _) (measurable_of_countable _) (measurable_of_countable _)
    hpos hBayes with ⟨fstar, hfstar_val, _, hCstar, hmin⟩
  have hjoint_eq : ∀ (f : Fin 2 → Fin 2 → ℝ) (y' a y : Fin 2),
      predJoint μ X A Y f y' a y =
        if y' = 1 then (1 / 4 : ℝ) * f y a else (1 / 4 : ℝ) * (1 - f y a) := by
    intro f y' a y
    have htot : (Fintype.card Ω : ℝ) = 4 := by norm_num [Ω]
    simp only [predJoint, omegaPredJoint, hcell]
    split_ifs <;> rw [uniform_setIntegral_singleton, htot] <;> simp [X, A, one_div]
  have hloss_eq : ∀ f : Fin 2 → Fin 2 → ℝ,
      predLoss μ X A Y ℓ f =
        (1 / 4 : ℝ) * (f 0 0 + f 0 1 + (1 - f 1 0) + (1 - f 1 1)) := by
    intro f
    simp only [predLoss, jointLoss, Fin.sum_univ_two, hjoint_eq, ℓ]
    norm_num
    ring
  have hpos_sum : 0 < fstar 0 0 + fstar 0 1 := by
    simp only [C, hjoint_eq] at hCstar
    norm_num at hCstar
    linarith
  have hsum_le : fstar 0 0 + fstar 0 1 ≤ 2 := by
    linarith [(hfstar_val.2 0 0).2, (hfstar_val.2 0 1).2]
  let fbetter : Fin 2 → Fin 2 → ℝ := fun x _ => if x = 1 then 1 else (fstar 0 0 + fstar 0 1) / 4
  have hfb_val : IsValidPred fbetter := by
    refine ⟨measurable_of_countable _, fun x _ => ?_⟩
    dsimp [fbetter]
    split_ifs <;> constructor <;> linarith
  have hCfb : C (predJoint μ X A Y fbetter) := by
    simp only [C, hjoint_eq, fbetter]
    norm_num
    linarith
  have hle := hmin fbetter hfb_val hCfb
  rw [hloss_eq fstar, hloss_eq fbetter] at hle
  simp only [fbetter] at hle
  norm_num at hle
  linarith [(hfstar_val.2 1 0).2, (hfstar_val.2 1 1).2]

-- Proof of Lemma 5.5 (lem:pythagoras) — Skeleton for verify_sketch!
theorem prove_claim_6 : claim_6 := by
  intro Ω _ μ _ A Y R R' hA hY hR hR' hpos hR01 hR'01 a p ⟨t, hp⟩
  refine ⟨rocCurve μ A Y R' a t, ⟨t, rfl⟩, ?_⟩
  have hcoord : ∀ y : Fin 2,
      |condProbAY μ A Y {ω | t < R ω} a y - condProbAY μ A Y {ω | t < R' ω} a y| ≤
        condKolmogorovDist μ A Y R R' := by
    intro y
    have hbdd : BddAbove ((fun s : ℝ =>
        |condProbAY μ A Y {ω | s < R ω} a y -
         condProbAY μ A Y {ω | s < R' ω} a y|) '' Set.Icc (0 : ℝ) 1) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨s, _, rfl⟩
      have hc0 : ∀ (Z : Ω → ℝ), 0 ≤ condProbAY μ A Y {ω | s < Z ω} a y ∧
          condProbAY μ A Y {ω | s < Z ω} a y ≤ 1 := by
        intro Z
        unfold condProbAY
        have hden : 0 < (μ {ω | A ω = a ∧ Y ω = y}).toReal := hpos a y
        constructor
        · exact div_nonneg ENNReal.toReal_nonneg hden.le
        · rw [div_le_one hden]
          exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right)
      have h1 := hc0 R
      have h2 := hc0 R'
      rw [abs_le]; constructor <;> linarith
    have hsup_le : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |condProbAY μ A Y {ω | s < R ω} a y - condProbAY μ A Y {ω | s < R' ω} a y| ≤
          condKolmogorovDist μ A Y R R' := by
      intro s hs
      have h1 : |condProbAY μ A Y {ω | s < R ω} a y - condProbAY μ A Y {ω | s < R' ω} a y| ≤
          sSup ((fun u : ℝ =>
            |condProbAY μ A Y {ω | u < R ω} a y -
             condProbAY μ A Y {ω | u < R' ω} a y|) '' Set.Icc (0 : ℝ) 1) :=
        le_csSup hbdd ⟨s, hs, rfl⟩
      exact h1.trans (Finset.le_sup' (f := fun q : Fin 2 × Fin 2 =>
        sSup ((fun u : ℝ =>
          |condProbAY μ A Y {ω | u < R ω} q.1 q.2 -
           condProbAY μ A Y {ω | u < R' ω} q.1 q.2|) '' Set.Icc (0 : ℝ) 1))
        (Finset.mem_univ (a, y)))
    have hd_nonneg : 0 ≤ condKolmogorovDist μ A Y R R' := by
      exact le_trans (abs_nonneg _) (hsup_le 0 ⟨le_rfl, zero_le_one⟩)
    by_cases ht0 : t < 0
    · have h1 : {ω | t < R ω} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact lt_of_lt_of_le ht0 (hR01 ω).1
      have h2 : {ω | t < R' ω} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact lt_of_lt_of_le ht0 (hR'01 ω).1
      rw [h1, h2, sub_self, abs_zero]; exact hd_nonneg
    · by_cases ht1 : 1 < t
      · have h1 : {ω | t < R ω} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact le_trans (hR01 ω).2 ht1.le
        have h2 : {ω | t < R' ω} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact le_trans (hR'01 ω).2 ht1.le
        rw [h1, h2, sub_self, abs_zero]; exact hd_nonneg
      · exact hsup_le t ⟨not_lt.mp ht0, not_lt.mp ht1⟩
  rw [hp]
  have h0 := hcoord 0
  have h1 := hcoord 1
  have hd : 0 ≤ condKolmogorovDist μ A Y R R' := le_trans (abs_nonneg _) h0
  have hsq : ((rocCurve μ A Y R a t).1 - (rocCurve μ A Y R' a t).1) ^ 2 +
      ((rocCurve μ A Y R a t).2 - (rocCurve μ A Y R' a t).2) ^ 2 ≤
      (Real.sqrt 2 * condKolmogorovDist μ A Y R R') ^ 2 := by
    dsimp only [rocCurve]
    have h0sq : (condProbAY μ A Y {ω | t < R ω} a 0 - condProbAY μ A Y {ω | t < R' ω} a 0) ^ 2 ≤
        (condKolmogorovDist μ A Y R R') ^ 2 := by
      rw [← sq_abs (condProbAY μ A Y {ω | t < R ω} a 0 - condProbAY μ A Y {ω | t < R' ω} a 0)]
      nlinarith [abs_nonneg (condProbAY μ A Y {ω | t < R ω} a 0 - condProbAY μ A Y {ω | t < R' ω} a 0)]
    have h1sq : (condProbAY μ A Y {ω | t < R ω} a 1 - condProbAY μ A Y {ω | t < R' ω} a 1) ^ 2 ≤
        (condKolmogorovDist μ A Y R R') ^ 2 := by
      rw [← sq_abs (condProbAY μ A Y {ω | t < R ω} a 1 - condProbAY μ A Y {ω | t < R' ω} a 1)]
      nlinarith [abs_nonneg (condProbAY μ A Y {ω | t < R ω} a 1 - condProbAY μ A Y {ω | t < R' ω} a 1)]
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [mul_pow, hs2]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg 2) hd, hsq⟩

-- Refutation of Theorem 5.6 (thm:near-optimality)
theorem refute_claim_7 : ¬ claim_7 := by
  intro hclaim
  let Ω := Fin 2 × Fin 2
  let μ : Measure Ω := (Fintype.card Ω : ENNReal)⁻¹ • Measure.count
  have : IsProbabilityMeasure μ := uniform_count_isProb (by decide)
  let X : Ω → Fin 2 := fun ω => ω.1
  let A : Ω → Fin 2 := fun ω => ω.2
  let Y : Ω → Fin 2 := fun ω => ω.1
  let R : Fin 2 → Fin 2 → ℝ := fun x _ => if x = 1 then 1 else 0
  let Rhat : Ω → ℝ := fun _ => 0
  let ℓ : Fin 2 → Fin 2 → ℝ := fun y' y => if y' = y then 0 else 10
  have hpos : HasPosAY μ A Y := by
    intro a y
    change 0 < (μ {ω | ω.2 = a ∧ ω.1 = y}).toReal
    rw [uniform_count_toReal]
    have hc : (Finset.univ.filter fun ω : Ω => ω.2 = a ∧ ω.1 = y).card = 1 := by
      fin_cases a <;> fin_cases y <;> decide
    have htot : Fintype.card Ω = 4 := by decide
    rw [hc, htot]; norm_num
  have hcell : ∀ a y : Fin 2, {ω : Ω | A ω = a ∧ Y ω = y} = {(y, a)} := by
    intro a y; ext ⟨y', a'⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; exact ⟨fun ⟨h1, h2⟩ => Prod.ext h2 h1, fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  have hAset : ∀ a : Fin 2, {ω : Ω | A ω = a} = {(0, a), (1, a)} := by
    intro a; ext ⟨y', a'⟩; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro ha
      rcases (show y' = 0 ∨ y' = 1 by omega) with rfl | rfl
      · exact Or.inl (Prod.ext rfl ha)
      · exact Or.inr (Prod.ext rfl ha)
    · rintro (h | h) <;> cases h <;> rfl
  have hBayes : IsBayesOptReg μ X A Y R := by
    refine ⟨⟨measurable_of_countable _, fun x _ => by dsimp [R]; split_ifs <;> norm_num⟩, ?_⟩
    intro h _ a
    have hne : ((0 : Fin 2), a) ≠ (1, a) := by
      intro heq
      have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst heq
      exact absurd h01 (by decide)
    rw [hcell a 1, hAset a, uniform_setIntegral_singleton,
      uniform_setIntegral_pair (by decide) hne]
    simp [X, R, Ω]
  have hbdd_ell : ∃ M : ℝ, ∀ y' y : Fin 2, |ℓ y' y| ≤ M := by
    refine ⟨10, fun y' y => ?_⟩
    dsimp [ℓ]; split_ifs <;> norm_num
  have hres := (hclaim Ω (Fin 2) μ X A Y R Rhat ℓ
    (measurable_of_countable _) (measurable_of_countable _) (measurable_of_countable _)
    hpos hBayes (measurable_const) (fun _ => ⟨le_rfl, zero_le_one⟩) hbdd_ell).1
  rcases hres with ⟨Ystar, Yhat, _, _, hopt, _, ⟨g, _, hYhat_eq⟩, _, hineq⟩
  have hjoint_eq : ∀ (p : Ω → ℝ) (y' a y : Fin 2),
      omegaPredJoint μ A Y p y' a y =
        if y' = 1 then (1 / 4 : ℝ) * p (y, a) else (1 / 4 : ℝ) * (1 - p (y, a)) := by
    intro p y' a y
    have htot : (Fintype.card Ω : ℝ) = 4 := by norm_num [Ω]
    simp only [omegaPredJoint, hcell]
    split_ifs <;> rw [uniform_setIntegral_singleton, htot] <;> simp [one_div]
  have hYstar_le : predLoss μ X A Y ℓ Ystar ≤ 0 := by
    have hR_eo : omegaPredEqualizedOdds μ A Y (fun ω => R (X ω) (A ω)) := by
      intro y
      have htot : (μ {ω : Ω | A ω = 0 ∧ Y ω = y}).toReal = (μ {ω : Ω | A ω = 1 ∧ Y ω = y}).toReal := by
        rw [hcell 0 y, hcell 1 y, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.count_singleton, Measure.count_singleton]
      simp only [hjoint_eq, htot, X, R]
    have hle := hopt R hBayes.1 hR_eo
    have hR_loss : predLoss μ X A Y ℓ R = 0 := by
      simp only [predLoss, predJoint, jointLoss, Fin.sum_univ_two, hjoint_eq, X, R, ℓ]
      norm_num
    linarith
  have hYhat_loss : omegaPredLoss μ A Y ℓ Yhat = 5 := by
    simp only [omegaPredLoss, jointLoss, Fin.sum_univ_two, hjoint_eq, hYhat_eq, Rhat, A, ℓ]
    norm_num
    ring
  have hdK_le : condKolmogorovDist μ A Y Rhat (fun ω => R (X ω) (A ω)) ≤ 1 := by
    unfold condKolmogorovDist
    rw [Finset.sup'_le_iff]
    intro q _
    apply csSup_le
    · exact ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    · rintro _ ⟨s, _, rfl⟩
      have hc0 : ∀ (Z : Ω → ℝ), 0 ≤ condProbAY μ A Y {ω | s < Z ω} q.1 q.2 ∧
          condProbAY μ A Y {ω | s < Z ω} q.1 q.2 ≤ 1 := by
        intro Z
        unfold condProbAY
        have hden : 0 < (μ {ω | A ω = q.1 ∧ Y ω = q.2}).toReal := hpos q.1 q.2
        constructor
        · exact div_nonneg ENNReal.toReal_nonneg hden.le
        · rw [div_le_one hden]
          exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right)
      have h1 := hc0 Rhat
      have h2 := hc0 (fun ω => R (X ω) (A ω))
      rw [abs_le]; constructor <;> linarith
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

-- Corollary 5.3 (cor:bayes-opt-fair)
def claim_5 : Prop :=
  ∀ (Ω XType : Type) [MeasurableSpace Ω] [MeasurableSpace XType]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → XType) (A Y : Ω → Fin 2) (R : XType → Fin 2 → ℝ)
    (ℓ : Fin 2 → Fin 2 → ℝ),
    Measurable X → Measurable A → Measurable Y → HasPosAY μ A Y →
    IsBayesOptReg μ X A Y R →
    (∃ fstar : XType → Fin 2 → ℝ,
      IsValidPred fstar ∧ IsDerivedFromReg R fstar ∧
      omegaPredEqualizedOdds μ A Y (fun ω => fstar (X ω) (A ω)) ∧
      ∀ f : XType → Fin 2 → ℝ, IsValidPred f →
        omegaPredEqualizedOdds μ A Y (fun ω => f (X ω) (A ω)) →
        predLoss μ X A Y ℓ fstar ≤ predLoss μ X A Y ℓ f) ∧
    (∃ fstar : XType → Fin 2 → ℝ,
      IsValidPred fstar ∧ IsDerivedFromReg R fstar ∧
      omegaPredEqualOpportunity μ A Y (fun ω => fstar (X ω) (A ω)) ∧
      ∀ f : XType → Fin 2 → ℝ, IsValidPred f →
        omegaPredEqualOpportunity μ A Y (fun ω => f (X ω) (A ω)) →
        predLoss μ X A Y ℓ fstar ≤ predLoss μ X A Y ℓ f)

-- Helper: bounded measurable function on a finite measure is integrable
lemma integrable_of_bounded_Icc {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 2) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable 2 (Filter.Eventually.of_forall hb)

-- Helper: Bayes optimal regressor integral identity for Y = 0
lemma bayes_opt_y0 {Ω XType : Type*} [MeasurableSpace Ω] [MeasurableSpace XType]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → XType) (A Y : Ω → Fin 2) (R : XType → Fin 2 → ℝ)
    (hX : Measurable X) (hA : Measurable A) (hY : Measurable Y)
    (hBayes : IsBayesOptReg μ X A Y R)
    (h : XType → Fin 2 → ℝ) (hh : IsValidPred h) (a : Fin 2) :
    ∫ ω in {ω | A ω = a ∧ Y ω = 0}, h (X ω) a ∂μ =
      ∫ ω in {ω | A ω = a}, h (X ω) a * (1 - R (X ω) a) ∂μ := by
  have hm_h : Measurable (fun ω => h (X ω) a) :=
    hh.1.comp (hX.prodMk measurable_const)
  have hm_R : Measurable (fun ω => R (X ω) a) :=
    hBayes.1.1.comp (hX.prodMk measurable_const)
  have hint_h : Integrable (fun ω => h (X ω) a) (μ.restrict {ω | A ω = a}) :=
    integrable_of_bounded_Icc _ hm_h (fun ω => by
      rw [abs_le]; constructor <;> linarith [(hh.2 (X ω) a).1, (hh.2 (X ω) a).2])
  have hint_hR : Integrable (fun ω => h (X ω) a * R (X ω) a) (μ.restrict {ω | A ω = a}) :=
    integrable_of_bounded_Icc _ (hm_h.mul hm_R) (fun ω => by
      rw [abs_le]; constructor <;>
        nlinarith [(hh.2 (X ω) a).1, (hh.2 (X ω) a).2, (hBayes.1.2 (X ω) a).1, (hBayes.1.2 (X ω) a).2])
  have hdisj : Disjoint {ω | A ω = a ∧ Y ω = 0} {ω | A ω = a ∧ Y ω = 1} := by
    rw [Set.disjoint_left]; intro ω h0 h1
    exact absurd (h0.2.symm.trans h1.2) (by decide)
  have hunion : {ω | A ω = a} = {ω | A ω = a ∧ Y ω = 0} ∪ {ω | A ω = a ∧ Y ω = 1} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro ha
      rcases (show Y ω = 0 ∨ Y ω = 1 by omega) with h0 | h1
      · exact Or.inl ⟨ha, h0⟩
      · exact Or.inr ⟨ha, h1⟩
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hsplit : ∫ ω in {ω | A ω = a}, h (X ω) a ∂μ =
      (∫ ω in {ω | A ω = a ∧ Y ω = 0}, h (X ω) a ∂μ) +
      (∫ ω in {ω | A ω = a ∧ Y ω = 1}, h (X ω) a ∂μ) := by
    have h0i : IntegrableOn (fun ω => h (X ω) a) {ω | A ω = a ∧ Y ω = 0} μ :=
      (integrable_of_bounded_Icc μ hm_h (fun ω => by
        rw [abs_le]; constructor <;> linarith [(hh.2 (X ω) a).1, (hh.2 (X ω) a).2])).integrableOn
    have h1i : IntegrableOn (fun ω => h (X ω) a) {ω | A ω = a ∧ Y ω = 1} μ :=
      (integrable_of_bounded_Icc μ hm_h (fun ω => by
        rw [abs_le]; constructor <;> linarith [(hh.2 (X ω) a).1, (hh.2 (X ω) a).2])).integrableOn
    have hm1 : MeasurableSet {ω | A ω = a ∧ Y ω = 1} :=
      (hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton 1))
    conv_lhs => rw [hunion]
    exact setIntegral_union hdisj hm1 h0i h1i
  have hy1 := hBayes.2 h hh a
  have hsub : ∫ ω in {ω | A ω = a}, h (X ω) a * (1 - R (X ω) a) ∂μ =
      (∫ ω in {ω | A ω = a}, h (X ω) a ∂μ) -
      (∫ ω in {ω | A ω = a}, h (X ω) a * R (X ω) a ∂μ) := by
    have heq : (fun ω => h (X ω) a * (1 - R (X ω) a)) =
        fun ω => h (X ω) a - h (X ω) a * R (X ω) a := by ext ω; ring
    rw [heq]
    exact integral_sub hint_h hint_hR
  linarith

-- Part A of Corollary 5.3: Sufficiency of (R, A) via Radon-Nikodym
lemma bayes_sufficiency_derived {Ω XType : Type*} [MeasurableSpace Ω] [MeasurableSpace XType]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → XType) (A Y : Ω → Fin 2) (R : XType → Fin 2 → ℝ)
    (hX : Measurable X)
    (hBayes : IsBayesOptReg μ X A Y R)
    (f : XType → Fin 2 → ℝ) (hf : IsValidPred f) :
    ∃ g : ℝ → Fin 2 → ℝ, IsValidPred g ∧
      ∀ a : Fin 2,
        (∫ ω in {ω | A ω = a}, g (R (X ω) a) a * (1 - R (X ω) a) ∂μ =
         ∫ ω in {ω | A ω = a}, f (X ω) a * (1 - R (X ω) a) ∂μ) ∧
        (∫ ω in {ω | A ω = a}, g (R (X ω) a) a * R (X ω) a ∂μ =
         ∫ ω in {ω | A ω = a}, f (X ω) a * R (X ω) a ∂μ) := by
  have h_one : ∀ a : Fin 2, ∃ ga : ℝ → ℝ, Measurable ga ∧ (∀ r, 0 ≤ ga r ∧ ga r ≤ 1) ∧
      (∫ ω in {ω | A ω = a}, ga (R (X ω) a) * (1 - R (X ω) a) ∂μ =
       ∫ ω in {ω | A ω = a}, f (X ω) a * (1 - R (X ω) a) ∂μ) ∧
      (∫ ω in {ω | A ω = a}, ga (R (X ω) a) * R (X ω) a ∂μ =
       ∫ ω in {ω | A ω = a}, f (X ω) a * R (X ω) a ∂μ) := by
    intro a
    let μa : Measure Ω := μ.restrict {ω | A ω = a}
    let ra : Ω → ℝ := fun ω => R (X ω) a
    let fa : Ω → ℝ := fun ω => f (X ω) a
    have hm_ra : Measurable ra := hBayes.1.1.comp (hX.prodMk measurable_const)
    have hm_fa : Measurable fa := hf.1.comp (hX.prodMk measurable_const)
    let νa : Measure ℝ := μa.map ra
    let la : Measure ℝ := (μa.withDensity (fun ω => ENNReal.ofReal (fa ω))).map ra
    have hle_wd : μa.withDensity (fun ω => ENNReal.ofReal (fa ω)) ≤ μa := by
      calc μa.withDensity (fun ω => ENNReal.ofReal (fa ω))
          ≤ μa.withDensity 1 := withDensity_mono (Filter.Eventually.of_forall fun ω => ENNReal.ofReal_le_one.mpr (hf.2 (X ω) a).2)
        _ = μa := withDensity_one
    have hle : la ≤ νa := Measure.map_mono hle_wd hm_ra
    have hac : la ≪ νa := Measure.absolutelyContinuous_of_le hle
    have : IsFiniteMeasure νa := Measure.isFiniteMeasure_map μa ra
    have : IsFiniteMeasure la := isFiniteMeasure_of_le νa hle
    let ga : ℝ → ℝ := fun r => min 1 ((la.rnDeriv νa r).toReal)
    have hm_ga : Measurable ga := measurable_const.min (Measure.measurable_rnDeriv la νa).ennreal_toReal
    have hga01 : ∀ r, 0 ≤ ga r ∧ ga r ≤ 1 := fun r =>
      ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩
    have hga_ae : ∀ᵐ r ∂νa, ENNReal.ofReal (ga r) = la.rnDeriv νa r := by
      filter_upwards [Measure.rnDeriv_le_one_of_le hle] with r hr
      have hne : la.rnDeriv νa r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hr
      have hle1 : (la.rnDeriv νa r).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hr
      simp only [ga, min_eq_right hle1, ENNReal.ofReal_toReal hne]
    have hpsi : ∀ (ψ : ℝ → ℝ), Measurable ψ → (∀ r, 0 ≤ ψ r) → (∀ r ∈ Set.Icc (0 : ℝ) 1, ψ r ≤ 1) →
        ∫ ω in {ω | A ω = a}, ga (ra ω) * ψ (ra ω) ∂μ =
        ∫ ω in {ω | A ω = a}, fa ω * ψ (ra ω) ∂μ := by
      intro ψ hψ hψ0 hψ1
      have hL1 : ∫⁻ ω, ENNReal.ofReal (ga (ra ω) * ψ (ra ω)) ∂μa =
          ∫⁻ r, ENNReal.ofReal (ga r) * ENNReal.ofReal (ψ r) ∂νa := by
        have hmp := lintegral_map (μ := μa) (f := fun r => ENNReal.ofReal (ga r) * ENNReal.ofReal (ψ r))
          (hm_ga.ennreal_ofReal.mul hψ.ennreal_ofReal) hm_ra
        rw [hmp]
        congr 1; ext ω; exact ENNReal.ofReal_mul (hga01 (ra ω)).1
      have hL2 : ∫⁻ r, ENNReal.ofReal (ga r) * ENNReal.ofReal (ψ r) ∂νa =
          ∫⁻ r, la.rnDeriv νa r * ENNReal.ofReal (ψ r) ∂νa := by
        apply lintegral_congr_ae
        filter_upwards [hga_ae] with r hr
        rw [hr]
      have hL3 : ∫⁻ r, la.rnDeriv νa r * ENNReal.ofReal (ψ r) ∂νa =
          ∫⁻ r, ENNReal.ofReal (ψ r) ∂la := by
        have hwd := lintegral_withDensity_eq_lintegral_mul νa (Measure.measurable_rnDeriv la νa) hψ.ennreal_ofReal
        rw [Measure.withDensity_rnDeriv_eq la νa hac] at hwd
        simpa only [Pi.mul_apply] using hwd.symm
      have hL4 : ∫⁻ r, ENNReal.ofReal (ψ r) ∂la =
          ∫⁻ ω, ENNReal.ofReal (fa ω * ψ (ra ω)) ∂μa := by
        rw [lintegral_map hψ.ennreal_ofReal hm_ra,
          lintegral_withDensity_eq_lintegral_mul μa hm_fa.ennreal_ofReal (f := fun ω => ENNReal.ofReal (fa ω)) (g := fun ω => ENNReal.ofReal (ψ (ra ω))) (hψ.ennreal_ofReal.comp hm_ra)]
        congr 1; ext ω; simp only [Pi.mul_apply]; exact (ENNReal.ofReal_mul (hf.2 (X ω) a).1).symm
      have hL : ∫⁻ ω, ENNReal.ofReal (ga (ra ω) * ψ (ra ω)) ∂μa =
          ∫⁻ ω, ENNReal.ofReal (fa ω * ψ (ra ω)) ∂μa :=
        hL1.trans (hL2.trans (hL3.trans hL4))
      have h_int_lhs : ∫ ω in {ω | A ω = a}, ga (ra ω) * ψ (ra ω) ∂μ =
          (∫⁻ ω, ENNReal.ofReal (ga (ra ω) * ψ (ra ω)) ∂μa).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun ω => mul_nonneg (hga01 (ra ω)).1 (hψ0 (ra ω)))
          ((hm_ga.comp hm_ra).mul (hψ.comp hm_ra)).aestronglyMeasurable
      have h_int_rhs : ∫ ω in {ω | A ω = a}, fa ω * ψ (ra ω) ∂μ =
          (∫⁻ ω, ENNReal.ofReal (fa ω * ψ (ra ω)) ∂μa).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun ω => mul_nonneg (hf.2 (X ω) a).1 (hψ0 (ra ω)))
          (hm_fa.mul (hψ.comp hm_ra)).aestronglyMeasurable
      rw [h_int_lhs, h_int_rhs, hL]
    refine ⟨ga, hm_ga, hga01, ?_, ?_⟩
    · have h1 := hpsi (fun r => max 0 (1 - r)) (measurable_const.max (measurable_const.sub measurable_id))
        (fun r => le_max_left _ _) (fun r hr => max_le zero_le_one (by linarith [hr.1]))
      have heq_l : (fun ω => ga (ra ω) * max 0 (1 - ra ω)) = fun ω => ga (ra ω) * (1 - ra ω) := by
        ext ω; rw [max_eq_right (by linarith [(hBayes.1.2 (X ω) a).2])]
      have heq_r : (fun ω => fa ω * max 0 (1 - ra ω)) = fun ω => fa ω * (1 - ra ω) := by
        ext ω; rw [max_eq_right (by linarith [(hBayes.1.2 (X ω) a).2])]
      simpa [heq_l, heq_r] using h1
    · have h2 := hpsi (fun r => max 0 r) (measurable_const.max measurable_id)
        (fun r => le_max_left _ _) (fun r hr => max_le zero_le_one hr.2)
      have heq_l : (fun ω => ga (ra ω) * max 0 (ra ω)) = fun ω => ga (ra ω) * ra ω := by
        ext ω; rw [max_eq_right (hBayes.1.2 (X ω) a).1]
      have heq_r : (fun ω => fa ω * max 0 (ra ω)) = fun ω => fa ω * ra ω := by
        ext ω; rw [max_eq_right (hBayes.1.2 (X ω) a).1]
      simpa [heq_l, heq_r] using h2
  rcases h_one 0 with ⟨g0, hm0, h01_0, h0_0, h0_1⟩
  rcases h_one 1 with ⟨g1, hm1, h01_1, h1_0, h1_1⟩
  refine ⟨fun r a => if a = 0 then g0 r else g1 r, ?_, ?_⟩
  · refine ⟨?_, fun r a => by dsimp only; split_ifs <;> [exact h01_0 r; exact h01_1 r]⟩
    have hm_eq : MeasurableSet {p : ℝ × Fin 2 | p.2 = 0} :=
      measurable_snd (measurableSet_singleton 0)
    exact Measurable.ite hm_eq (hm0.comp measurable_fst) (hm1.comp measurable_fst)
  · intro a
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · simpa using ⟨h0_0, h0_1⟩
    · simpa using ⟨h1_0, h1_1⟩

-- Part B of Corollary 5.3: Neyman-Pearson Threshold Characterization & Compactness on [0, 1]

noncomputable def upperThresh (t c r : ℝ) : ℝ :=
  if t < r then 1 else if r = t then c else 0

lemma measurable_upperThresh (t c : ℝ) : Measurable (upperThresh t c) := by
  unfold upperThresh
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite (measurableSet_singleton t) measurable_const measurable_const)

lemma upperThresh_mem_Icc {t c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (r : ℝ) :
    0 ≤ upperThresh t c r ∧ upperThresh t c r ≤ 1 := by
  unfold upperThresh
  split_ifs <;> constructor <;> linarith

lemma integral_upperThresh (ν : Measure ℝ) [IsFiniteMeasure ν] (t c : ℝ) :
    ∫ r, upperThresh t c r ∂ν = (ν (Set.Ioi t)).toReal + c * (ν {t}).toReal := by
  have heq : upperThresh t c =
      fun r => Set.indicator (Set.Ioi t) (fun _ => (1 : ℝ)) r + Set.indicator {t} (fun _ => c) r := by
    ext r
    simp only [upperThresh, Set.indicator_apply, Set.mem_Ioi, Set.mem_singleton_iff]
    by_cases h1 : t < r
    · have h2 : r ≠ t := h1.ne'
      simp [h1, h2]
    · by_cases h2 : r = t
      · simp [h2]
      · simp [h1, h2]
  rw [heq, integral_add
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
    ((integrable_const c).indicator (measurableSet_singleton t)),
    integral_indicator_const _ measurableSet_Ioi,
    integral_indicator_const _ (measurableSet_singleton t)]
  simp [Measure.real, mul_comm]

lemma exists_upper_threshold_mass (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (m : ℝ) (hm0 : 0 ≤ m) (hmV : m ≤ (ν Set.univ).toReal) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ c ∈ Set.Icc (0 : ℝ) 1, ∫ r, upperThresh t c r ∂ν = m := by
  have hIoi1 : (ν (Set.Ioi (1 : ℝ))).toReal = 0 := by
    have hsub : Set.Ioi (1 : ℝ) ⊆ (Set.Icc (0 : ℝ) 1)ᶜ := by
      intro x hx; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]; right; exact hx
    have h0 : ν (Set.Ioi (1 : ℝ)) = 0 := measure_mono_null hsub hsupp
    simp [h0]
  have hIci0 : (ν (Set.Ici (0 : ℝ))).toReal = (ν Set.univ).toReal := by
    have hsub : (Set.Ici (0 : ℝ))ᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ := by
      intro x hx; simp only [Set.mem_compl_iff, Set.mem_Ici, not_le] at hx
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]; left; exact hx
    have h0 : ν (Set.Ici (0 : ℝ))ᶜ = 0 := measure_mono_null hsub hsupp
    have huniv : ν Set.univ = ν (Set.Ici (0 : ℝ)) + ν (Set.Ici (0 : ℝ))ᶜ := by
      rw [← measure_union disjoint_compl_right measurableSet_Ici.compl, Set.union_compl_self]
    rw [huniv, h0, add_zero]
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | m ≤ (ν (Set.Ioi t)).toReal}
  have h_exists_t : ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (ν (Set.Ioi t)).toReal ≤ m ∧ m ≤ (ν (Set.Ici t)).toReal := by
    by_cases hS : S.Nonempty
    · let t := sSup S
      have hbdd : BddAbove S := ⟨1, fun x hx => hx.1.2⟩
      have ht0 : 0 ≤ t := by
        rcases hS with ⟨s, hs⟩
        exact le_trans hs.1.1 (le_csSup hbdd hs)
      have ht1 : t ≤ 1 := csSup_le hS (fun x hx => hx.1.2)
      refine ⟨t, ⟨ht0, ht1⟩, ?_, ?_⟩
      · by_cases heq1 : t = 1
        · rw [heq1, hIoi1]; exact hm0
        · have hlt1 : t < 1 := lt_of_le_of_ne ht1 heq1
          let seq : ℕ → Set ℝ := fun n => Set.Ioi (t + (1 - t) / ((n : ℝ) + 1))
          have hmono : Monotone seq := by
            intro i j hij x hx
            simp only [seq, Set.mem_Ioi] at hx ⊢
            have hle : (1 - t) / ((j : ℝ) + 1) ≤ (1 - t) / ((i : ℝ) + 1) :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
            linarith
          have hunion : ⋃ n, seq n = Set.Ioi t := by
            ext x; simp only [Set.mem_iUnion, seq, Set.mem_Ioi]
            constructor
            · rintro ⟨n, hn⟩
              have hpos : 0 < (1 - t) / ((n : ℝ) + 1) := div_pos (by linarith) (by positivity)
              linarith
            · intro hx
              rcases exists_nat_gt ((1 - t) / (x - t)) with ⟨n, hn⟩
              refine ⟨n, ?_⟩
              have h1 : 1 - t < (n : ℝ) * (x - t) := (div_lt_iff₀ (by linarith)).mp hn
              have h2 : (1 - t) / ((n : ℝ) + 1) < x - t := by
                rw [div_lt_iff₀ (by positivity)]
                nlinarith
              linarith
          have htend : Filter.Tendsto (fun n => (ν (seq n)).toReal) Filter.atTop
              (nhds (ν (Set.Ioi t)).toReal) := by
            have h1 := tendsto_measure_iUnion_atTop (μ := ν) hmono
            rw [hunion] at h1
            exact (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp h1
          have hbound : ∀ n, (ν (seq n)).toReal ≤ m := by
            intro n
            have hnot : t + (1 - t) / ((n : ℝ) + 1) ∉ S := by
              intro hmem
              have hle := le_csSup hbdd hmem
              have hpos : 0 < (1 - t) / ((n : ℝ) + 1) := div_pos (by linarith) (by positivity)
              linarith
            have hin : t + (1 - t) / ((n : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := by
              constructor
              · have hpos : 0 < (1 - t) / ((n : ℝ) + 1) := div_pos (by linarith) (by positivity)
                linarith
              · have hle1 : (1 - t) / ((n : ℝ) + 1) ≤ 1 - t :=
                  div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
                linarith
            have hlt : (ν (seq n)).toReal < m := by
              by_contra hge
              exact hnot ⟨hin, not_lt.mp hge⟩
            exact hlt.le
          exact le_of_tendsto htend (Filter.Eventually.of_forall hbound)
      · let seq : ℕ → Set ℝ := fun n => Set.Ioi (t - 1 / ((n : ℝ) + 1))
        have hanti : Antitone seq := by
          intro i j hij x hx
          simp only [seq, Set.mem_Ioi] at hx ⊢
          have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
          linarith
        have hinter : ⋂ n, seq n = Set.Ici t := by
          ext x; simp only [Set.mem_iInter, seq, Set.mem_Ioi, Set.mem_Ici]
          constructor
          · intro hx
            by_contra hlt
            push Not at hlt
            rcases exists_nat_gt (1 / (t - x)) with ⟨n, hn⟩
            have h1 : 1 < (n : ℝ) * (t - x) := (div_lt_iff₀ (by linarith)).mp hn
            have h2 : 1 / ((n : ℝ) + 1) < t - x := by
              rw [div_lt_iff₀ (by positivity)]
              nlinarith
            linarith [hx n]
          · intro hx n
            have hpos : 0 < 1 / ((n : ℝ) + 1) := div_pos one_pos (by positivity)
            linarith
        have htend : Filter.Tendsto (fun n => (ν (seq n)).toReal) Filter.atTop
            (nhds (ν (Set.Ici t)).toReal) := by
          have h1 := tendsto_measure_iInter_atTop (μ := ν) (s := seq)
            (fun n => (measurableSet_Ioi (a := t - 1 / ((n : ℝ) + 1))).nullMeasurableSet)
            hanti ⟨0, measure_ne_top ν _⟩
          rw [hinter] at h1
          exact (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp h1
        have hbound : ∀ n, m ≤ (ν (seq n)).toReal := by
          intro n
          have hlt : t - 1 / ((n : ℝ) + 1) < sSup S := by
            have hpos : 0 < 1 / ((n : ℝ) + 1) := div_pos one_pos (by positivity)
            linarith
          rcases (lt_csSup_iff hbdd hS).mp hlt with ⟨s, hs, hts⟩
          have hsub : Set.Ioi s ⊆ seq n := fun x hx => lt_trans hts hx
          exact le_trans hs.2 (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub))
        exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
      · by_contra hgt
        exact hS ⟨0, ⟨le_rfl, zero_le_one⟩, le_of_not_ge hgt⟩
      · rw [hIci0]; exact hmV
  rcases h_exists_t with ⟨t, ht, hlo, hhi⟩
  have hsplit : (ν (Set.Ici t)).toReal = (ν (Set.Ioi t)).toReal + (ν {t}).toReal := by
    have hunion : Set.Ici t = Set.Ioi t ∪ {t} := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
      exact le_iff_lt_or_eq.trans (by tauto)
    have hdisj : Disjoint (Set.Ioi t) {t} := by
      rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_Ioi, Set.mem_singleton_iff] at hx1 hx2; linarith
    rw [hunion, measure_union hdisj (measurableSet_singleton t),
      ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
  by_cases ha : (ν {t}).toReal = 0
  · refine ⟨t, ht, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [integral_upperThresh]
    linarith
  · have ha_pos : 0 < (ν {t}).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha)
    let c := (m - (ν (Set.Ioi t)).toReal) / (ν {t}).toReal
    have hc0 : 0 ≤ c := div_nonneg (by linarith) ha_pos.le
    have hc1 : c ≤ 1 := (div_le_one ha_pos).mpr (by linarith)
    refine ⟨t, ht, c, ⟨hc0, hc1⟩, ?_⟩
    rw [integral_upperThresh]
    dsimp [c]
    field_simp [ha]
    ring

lemma neyman_pearson_ineq (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (t c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (g : ℝ → ℝ) (hg_m : Measurable g) (hg01 : ∀ r, 0 ≤ g r ∧ g r ≤ 1) :
    (∫ r, g r * r ∂ν) - (∫ r, upperThresh t c r * r ∂ν) ≤
      t * ((∫ r, g r ∂ν) - (∫ r, upperThresh t c r ∂ν)) := by
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact hsupp
  have hint_fn : ∀ (f : ℝ → ℝ), Measurable f → (∀ r, 0 ≤ f r ∧ f r ≤ 1) →
      Integrable f ν ∧ Integrable (fun r => f r * r) ν := by
    intro f hfm hf01
    refine ⟨integrable_of_bounded_Icc ν hfm (fun r => by
      rw [abs_le]; constructor <;> linarith [(hf01 r).1, (hf01 r).2]), ?_⟩
    apply Integrable.of_bound (hfm.mul measurable_id).aestronglyMeasurable 1
    filter_upwards [hae] with r hr
    simp only [Real.norm_eq_abs, abs_le, Pi.mul_apply, id_eq]
    constructor <;> nlinarith [(hf01 r).1, (hf01 r).2, hr.1, hr.2]
  have ⟨hig, higr⟩ := hint_fn g hg_m hg01
  have ⟨hiu, hiur⟩ := hint_fn (upperThresh t c) (measurable_upperThresh t c) (upperThresh_mem_Icc hc0 hc1)
  have hnonneg : 0 ≤ ∫ r, (upperThresh t c r - g r) * (r - t) ∂ν := by
    apply integral_nonneg
    intro r
    dsimp only [Pi.zero_apply, upperThresh]
    split_ifs with h1 h2
    · exact mul_nonneg (by linarith [(hg01 r).2]) (by linarith)
    · rw [h2, sub_self, mul_zero]
    · have hlt : r < t := lt_of_le_of_ne (not_lt.mp h1) h2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hg01 r).1]) (by linarith)
  have hexp : (fun r => (upperThresh t c r - g r) * (r - t)) =
      fun r => (upperThresh t c r * r - g r * r) - t * (upperThresh t c r - g r) := by
    ext r; ring
  have hsub1 : ∫ r, ((upperThresh t c r * r - g r * r) - t * (upperThresh t c r - g r)) ∂ν =
      (∫ r, (upperThresh t c r * r - g r * r) ∂ν) - ∫ r, t * (upperThresh t c r - g r) ∂ν :=
    integral_sub (hiur.sub higr) ((hiu.sub hig).const_mul t)
  rw [hexp, hsub1, integral_sub hiur higr, integral_const_mul, integral_sub hiu hig] at hnonneg
  linarith

def achievableSet (ν : Measure ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ g : ℝ → ℝ, Measurable g ∧ (∀ r, 0 ≤ g r ∧ g r ≤ 1) ∧
    p = (∫ r, g r * (1 - r) ∂ν, ∫ r, g r * r ∂ν)}

lemma achievable_set_isCompact (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    IsCompact (achievableSet ν) := by
  let V : ℝ := (ν Set.univ).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (0 : ℝ) 1 := by rw [ae_iff]; exact hsupp
  have hint_id : Integrable (fun r : ℝ => r) ν := by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable 1
    filter_upwards [hae] with r hr
    simp only [Real.norm_eq_abs, abs_le, id_eq]; constructor <;> linarith [hr.1, hr.2]
  have hint_g : ∀ (g : ℝ → ℝ), Measurable g → (∀ r, 0 ≤ g r ∧ g r ≤ 1) →
      Integrable g ν ∧ Integrable (fun r => g r * r) ν ∧ Integrable (fun r => g r * (1 - r)) ν := by
    intro g hgm hg01
    have h1 : Integrable g ν := integrable_of_bounded_Icc ν hgm (fun r => by
      rw [abs_le]; constructor <;> linarith [(hg01 r).1, (hg01 r).2])
    have h2 : Integrable (fun r => g r * r) ν := by
      apply Integrable.of_bound (hgm.mul measurable_id).aestronglyMeasurable 1
      filter_upwards [hae] with r hr
      simp only [Real.norm_eq_abs, abs_le, Pi.mul_apply, id_eq]; constructor <;> nlinarith [(hg01 r).1, (hg01 r).2, hr.1, hr.2]
    have h3 : Integrable (fun r => g r * (1 - r)) ν := by
      have heq : (fun r => g r * (1 - r)) = fun r => g r - g r * r := by ext r; ring
      rw [heq]; exact h1.sub h2
    exact ⟨h1, h2, h3⟩
  let chooseTC (m : ℝ) : ℝ × ℝ :=
    if hm : m ∈ Set.Icc (0 : ℝ) V then
      let h := exists_upper_threshold_mass ν hsupp m hm.1 hm.2
      (h.choose, h.choose_spec.2.choose)
    else (0, 0)
  have hTC_spec : ∀ m ∈ Set.Icc (0 : ℝ) V,
      (chooseTC m).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (chooseTC m).2 ∈ Set.Icc (0 : ℝ) 1 ∧
      ∫ r, upperThresh (chooseTC m).1 (chooseTC m).2 r ∂ν = m := by
    intro m hm
    simp only [chooseTC, hm, ↓reduceDIte]
    let h := exists_upper_threshold_mass ν hsupp m hm.1 hm.2
    exact ⟨h.choose_spec.1, h.choose_spec.2.choose_spec.1, h.choose_spec.2.choose_spec.2⟩
  let hmax (m : ℝ) : ℝ := ∫ r, upperThresh (chooseTC m).1 (chooseTC m).2 r * r ∂ν
  have hmax_ub : ∀ (g : ℝ → ℝ), Measurable g → (∀ r, 0 ≤ g r ∧ g r ≤ 1) →
      ∫ r, g r * r ∂ν ≤ hmax (∫ r, g r ∂ν) := by
    intro g hgm hg01
    have ⟨hig, _, _⟩ := hint_g g hgm hg01
    have hm0 : 0 ≤ ∫ r, g r ∂ν := integral_nonneg (fun r => (hg01 r).1)
    have hmV : ∫ r, g r ∂ν ≤ V := by
      have hle : ∫ r, g r ∂ν ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν :=
        integral_mono hig (integrable_const 1) (fun r => (hg01 r).2)
      simpa [V, Measure.real] using hle
    have hsp := hTC_spec (∫ r, g r ∂ν) ⟨hm0, hmV⟩
    have hnp := neyman_pearson_ineq ν hsupp (chooseTC (∫ r, g r ∂ν)).1 (chooseTC (∫ r, g r ∂ν)).2
      hsp.2.1.1 hsp.2.1.2 g hgm hg01
    rw [hsp.2.2, sub_self, mul_zero] at hnp
    linarith
  have hmax_lip : ∀ m1 ∈ Set.Icc (0 : ℝ) V, ∀ m2 ∈ Set.Icc (0 : ℝ) V,
      m1 ≤ m2 → 0 ≤ hmax m2 - hmax m1 ∧ hmax m2 - hmax m1 ≤ m2 - m1 := by
    intro m1 hm1 m2 hm2 hle
    have hs1 := hTC_spec m1 hm1
    have hs2 := hTC_spec m2 hm2
    have hnp1 := neyman_pearson_ineq ν hsupp (chooseTC m1).1 (chooseTC m1).2
      hs1.2.1.1 hs1.2.1.2 (upperThresh (chooseTC m2).1 (chooseTC m2).2)
      (measurable_upperThresh _ _) (upperThresh_mem_Icc hs2.2.1.1 hs2.2.1.2)
    have hnp2 := neyman_pearson_ineq ν hsupp (chooseTC m2).1 (chooseTC m2).2
      hs2.2.1.1 hs2.2.1.2 (upperThresh (chooseTC m1).1 (chooseTC m1).2)
      (measurable_upperThresh _ _) (upperThresh_mem_Icc hs1.2.1.1 hs1.2.1.2)
    rw [hs1.2.2, hs2.2.2] at hnp1 hnp2
    constructor
    · nlinarith [hs2.1.1]
    · nlinarith [hs1.1.2]
  have hmax_cont : ContinuousOn hmax (Set.Icc (0 : ℝ) V) := by
    rw [Metric.continuousOn_iff]
    intro m1 hm1 ε hε
    refine ⟨ε, hε, fun m2 hm2 hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total m1 m2 with hle | hle
    · have ⟨h1, h2⟩ := hmax_lip m1 hm1 m2 hm2 hle
      rw [abs_of_nonneg h1]
      have hd : m2 - m1 < ε := by rwa [abs_of_nonneg (by linarith)] at hdist
      linarith
    · have ⟨h1, h2⟩ := hmax_lip m2 hm2 m1 hm1 hle
      rw [abs_sub_comm, abs_of_nonneg h1]
      have hd : m1 - m2 < ε := by rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at hdist
      linarith
  let M : ℝ := ∫ r, r ∂ν
  let Cset : Set (ℝ × ℝ) :=
    {p | 0 ≤ p.1 ∧ p.1 ≤ V ∧ 0 ≤ p.2 ∧ p.2 ≤ V ∧
         0 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ V ∧
         M - hmax (V - (p.1 + p.2)) ≤ p.2 ∧ p.2 ≤ hmax (p.1 + p.2)}
  have hset_eq : achievableSet ν = Cset := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨g, hgm, hg01, hxy⟩
      have hx : x = ∫ r, g r * (1 - r) ∂ν := congrArg Prod.fst hxy
      have hy : y = ∫ r, g r * r ∂ν := congrArg Prod.snd hxy
      have ⟨hig, higr, hig1r⟩ := hint_g g hgm hg01
      have hsum : x + y = ∫ r, g r ∂ν := by
        rw [hx, hy, ← integral_add hig1r higr]
        congr 1; ext r; ring
      have hx0 : 0 ≤ x := by
        rw [hx]; apply integral_nonneg_of_ae
        filter_upwards [hae] with r hr
        exact mul_nonneg (hg01 r).1 (by linarith [hr.2])
      have hy0 : 0 ≤ y := by
        rw [hy]; apply integral_nonneg_of_ae
        filter_upwards [hae] with r hr
        exact mul_nonneg (hg01 r).1 hr.1
      have hmV : x + y ≤ V := by
        rw [hsum]
        have hle : ∫ r, g r ∂ν ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν :=
          integral_mono hig (integrable_const 1) (fun r => (hg01 r).2)
        simpa [V, Measure.real] using hle
      have h_ub : y ≤ hmax (x + y) := by rw [hsum, hy]; exact hmax_ub g hgm hg01
      have h_lb : M - hmax (V - (x + y)) ≤ y := by
        let g' : ℝ → ℝ := fun r => 1 - g r
        have hgm' : Measurable g' := measurable_const.sub hgm
        have hg01' : ∀ r, 0 ≤ g' r ∧ g' r ≤ 1 := fun r =>
          ⟨by linarith [(hg01 r).2], by linarith [(hg01 r).1]⟩
        have hm' : ∫ r, g' r ∂ν = V - (x + y) := by
          dsimp only [g']
          rw [integral_sub (integrable_const 1) hig, ← hsum]
          simp [V, Measure.real]
        have hr' : ∫ r, g' r * r ∂ν = M - y := by
          rw [hy]
          have heq : (fun r => g' r * r) = fun r => r - g r * r := by ext r; dsimp [g']; ring
          rw [heq, integral_sub hint_id higr]
        have hub' := hmax_ub g' hgm' hg01'
        rw [hm', hr'] at hub'
        linarith
      exact ⟨hx0, by linarith, hy0, by linarith, by linarith, hmV, h_lb, h_ub⟩
    · rintro ⟨hx0, _, hy0, _, hm0, hmV, hlb, hub⟩
      let m := x + y
      have hm_mem : m ∈ Set.Icc (0 : ℝ) V := ⟨hm0, hmV⟩
      have hm'_mem : V - m ∈ Set.Icc (0 : ℝ) V := ⟨by linarith, by linarith⟩
      let u := upperThresh (chooseTC m).1 (chooseTC m).2
      let u' := upperThresh (chooseTC (V - m)).1 (chooseTC (V - m)).2
      let l : ℝ → ℝ := fun r => 1 - u' r
      have hs_u := hTC_spec m hm_mem
      have hs_u' := hTC_spec (V - m) hm'_mem
      have hu_m : Measurable u := measurable_upperThresh _ _
      have hu_01 : ∀ r, 0 ≤ u r ∧ u r ≤ 1 := upperThresh_mem_Icc hs_u.2.1.1 hs_u.2.1.2
      have hu'_m : Measurable u' := measurable_upperThresh _ _
      have hu'_01 : ∀ r, 0 ≤ u' r ∧ u' r ≤ 1 := upperThresh_mem_Icc hs_u'.2.1.1 hs_u'.2.1.2
      have hl_m : Measurable l := measurable_const.sub hu'_m
      have hl_01 : ∀ r, 0 ≤ l r ∧ l r ≤ 1 := fun r => ⟨by linarith [(hu'_01 r).2], by linarith [(hu'_01 r).1]⟩
      have ⟨hiu, hiur, _⟩ := hint_g u hu_m hu_01
      have ⟨hiu', hiu'r, _⟩ := hint_g u' hu'_m hu'_01
      have ⟨hil, hilr, _⟩ := hint_g l hl_m hl_01
      have h_l_mass : ∫ r, l r ∂ν = m := by
        rw [integral_sub (integrable_const 1) hiu', hs_u'.2.2]
        simp [V, Measure.real]
      have h_l_r : ∫ r, l r * r ∂ν = M - hmax (V - m) := by
        have heq : (fun r => l r * r) = fun r => r - u' r * r := by ext r; dsimp [l]; ring
        rw [heq, integral_sub hint_id hiu'r]
      have h_u_mass : ∫ r, u r ∂ν = m := hs_u.2.2
      have h_u_r : ∫ r, u r * r ∂ν = hmax m := rfl
      by_cases hdeg : hmax m = M - hmax (V - m)
      · refine ⟨u, hu_m, hu_01, Prod.ext ?_ ?_⟩
        · have heq : (fun r => u r * (1 - r)) = fun r => u r - u r * r := by ext r; ring
          rw [heq, integral_sub hiu hiur, h_u_mass, h_u_r]; linarith
        · rw [h_u_r]; linarith
      · have hlt : M - hmax (V - m) < hmax m := lt_of_le_of_ne (le_trans hlb hub) (Ne.symm hdeg)
        let α := (y - (M - hmax (V - m))) / (hmax m - (M - hmax (V - m)))
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
        have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        let g : ℝ → ℝ := fun r => (1 - α) * l r + α * u r
        have hgm : Measurable g := (measurable_const.mul hl_m).add (measurable_const.mul hu_m)
        have hg01 : ∀ r, 0 ≤ g r ∧ g r ≤ 1 := fun r =>
          ⟨by nlinarith [(hl_01 r).1, (hu_01 r).1], by nlinarith [(hl_01 r).2, (hu_01 r).2]⟩
        have ⟨hig, higr, _⟩ := hint_g g hgm hg01
        have hg_mass : ∫ r, g r ∂ν = m := by
          rw [integral_add (hil.const_mul _) (hiu.const_mul _),
            integral_const_mul, integral_const_mul, h_l_mass, h_u_mass]; ring
        have hg_r : ∫ r, g r * r ∂ν = y := by
          have heq : (fun r => g r * r) = fun r => (1 - α) * (l r * r) + α * (u r * r) := by
            ext r; dsimp [g]; ring
          rw [heq, integral_add (hilr.const_mul _) (hiur.const_mul _),
            integral_const_mul, integral_const_mul, h_l_r, h_u_r]
          dsimp [α]
          have hden : hmax m - (M - hmax (V - m)) ≠ 0 := by linarith
          field_simp [hden]; ring
        refine ⟨g, hgm, hg01, Prod.ext ?_ hg_r.symm⟩
        have heq : (fun r => g r * (1 - r)) = fun r => g r - g r * r := by ext r; ring
        rw [heq, integral_sub hig higr, hg_mass, hg_r]
        dsimp [m]; ring
  rw [hset_eq]
  have hbox : IsCompact (Set.Icc (0 : ℝ) V ×ˢ Set.Icc (0 : ℝ) V) := isCompact_Icc.prod isCompact_Icc
  let S0 : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) V ×ˢ Set.Icc (0 : ℝ) V) ∩ {p | p.1 + p.2 ≤ V}
  have hS0_comp : IsCompact S0 := hbox.inter_right (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  let clampV (m : ℝ) : ℝ := max 0 (min V m)
  have hclamp_cont : Continuous clampV := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ m : ℝ, clampV m ∈ Set.Icc (0 : ℝ) V := fun m =>
    ⟨le_max_left _ _, max_le hV_nonneg (min_le_left _ _)⟩
  have hclamp_eq : ∀ m ∈ Set.Icc (0 : ℝ) V, clampV m = m := fun m hm => by
    dsimp [clampV]; rw [min_eq_right hm.2, max_eq_right hm.1]
  have hmax_ext_cont : Continuous (fun m => hmax (clampV m)) :=
    hmax_cont.comp_continuous hclamp_cont hclamp_mem
  have hcl1 : IsClosed {p : ℝ × ℝ | p.2 ≤ hmax (clampV (p.1 + p.2))} :=
    isClosed_le continuous_snd (hmax_ext_cont.comp (continuous_fst.add continuous_snd))
  have hcl2 : IsClosed {p : ℝ × ℝ | M - hmax (clampV (V - (p.1 + p.2))) ≤ p.2} :=
    isClosed_le (continuous_const.sub (hmax_ext_cont.comp (continuous_const.sub (continuous_fst.add continuous_snd))))
      continuous_snd
  have hC2 : IsCompact (S0 ∩ {p | p.2 ≤ hmax (clampV (p.1 + p.2))} ∩
      {p | M - hmax (clampV (V - (p.1 + p.2))) ≤ p.2}) :=
    (hS0_comp.inter_right hcl1).inter_right hcl2
  convert hC2 using 1
  ext ⟨x, y⟩
  simp only [Cset, S0, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx0, hxV, hy0, hyV, hm0, hmV, hlb, hub⟩
    have hc1 : clampV (x + y) = x + y := hclamp_eq _ ⟨hm0, hmV⟩
    have hc2 : clampV (V - (x + y)) = V - (x + y) := hclamp_eq _ ⟨by linarith, by linarith⟩
    rw [hc1, hc2]
    exact ⟨⟨⟨⟨⟨hx0, hxV⟩, ⟨hy0, hyV⟩⟩, hmV⟩, hub⟩, hlb⟩
  · rintro ⟨⟨⟨⟨⟨hx0, hxV⟩, ⟨hy0, hyV⟩⟩, hmV⟩, hub⟩, hlb⟩
    have hc1 : clampV (x + y) = x + y := hclamp_eq _ ⟨by linarith, hmV⟩
    have hc2 : clampV (V - (x + y)) = V - (x + y) := hclamp_eq _ ⟨by linarith, by linarith⟩
    rw [hc1] at hub; rw [hc2] at hlb
    exact ⟨hx0, hxV, hy0, hyV, by linarith, hmV, hlb, hub⟩

-- Proof of Corollary 5.3 (cor:bayes-opt-fair) in full measure-theoretic generality
theorem prove_claim_5 : claim_5 := by
  intro Ω XType _ _ μ _ X A Y R ℓ hX hA hY hpos hBayes
  let μa : Fin 2 → Measure Ω := fun a => μ.restrict {ω | A ω = a}
  let ra : Fin 2 → Ω → ℝ := fun a ω => R (X ω) a
  have hm_ra : ∀ a : Fin 2, Measurable (ra a) := fun a =>
    hBayes.1.1.comp (hX.prodMk measurable_const)
  let νa : Fin 2 → Measure ℝ := fun a => (μa a).map (ra a)
  have hfin_ν : ∀ a : Fin 2, IsFiniteMeasure (νa a) := fun a =>
    Measure.isFiniteMeasure_map (μa a) (ra a)
  have hsupp_ν : ∀ a : Fin 2, νa a (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    intro a
    rw [Measure.map_apply (hm_ra a) measurableSet_Icc.compl]
    have hemp : (ra a) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact hBayes.1.2 (X ω) a
    rw [hemp, measure_empty]
  have hcomp_a : ∀ a : Fin 2, IsCompact (achievableSet (νa a)) := fun a => by
    have : IsFiniteMeasure (νa a) := hfin_ν a
    exact achievable_set_isCompact (νa a) (hsupp_ν a)
  -- Express predJoint 1 a y and predLoss in terms of pair (p0, p1) in achievableSet(ν0) × achievableSet(ν1)
  let cAY : Fin 2 → Fin 2 → ℝ := fun a y => (μ {ω | A ω = a ∧ Y ω = y}).toReal
  have hcAY_pos : ∀ a y : Fin 2, 0 < cAY a y := hpos
  let pairObj : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pp =>
    ℓ 1 0 * pp.1.1 + ℓ 0 0 * (cAY 0 0 - pp.1.1) +
    ℓ 1 1 * pp.1.2 + ℓ 0 1 * (cAY 0 1 - pp.1.2) +
    ℓ 1 0 * pp.2.1 + ℓ 0 0 * (cAY 1 0 - pp.2.1) +
    ℓ 1 1 * pp.2.2 + ℓ 0 1 * (cAY 1 1 - pp.2.2)
  have hcont_obj : Continuous pairObj := by unfold pairObj; fun_prop
  have h_pred_joint0 : ∀ (f : XType → Fin 2 → ℝ), IsValidPred f → ∀ a y : Fin 2,
      predJoint μ X A Y f 0 a y = cAY a y - predJoint μ X A Y f 1 a y := by
    intro f hf a y
    have hm_f : Measurable (fun ω => f (X ω) (A ω)) := hf.1.comp (hX.prodMk hA)
    have hint : Integrable (fun ω => f (X ω) (A ω)) (μ.restrict {ω | A ω = a ∧ Y ω = y}) :=
      integrable_of_bounded_Icc _ hm_f (fun ω => by
        rw [abs_le]; constructor <;> linarith [(hf.2 (X ω) (A ω)).1, (hf.2 (X ω) (A ω)).2])
    simp only [predJoint, omegaPredJoint, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
    rw [integral_sub (integrable_const 1) hint]
    simp [cAY, Measure.real]
  have h_loss_eq : ∀ (f : XType → Fin 2 → ℝ), IsValidPred f →
      predLoss μ X A Y ℓ f = pairObj
        ((predJoint μ X A Y f 1 0 0, predJoint μ X A Y f 1 0 1),
         (predJoint μ X A Y f 1 1 0, predJoint μ X A Y f 1 1 1)) := by
    intro f hf
    simp only [predLoss, jointLoss, Fin.sum_univ_two, h_pred_joint0 f hf, pairObj]
    ring
  have h_joint_from_g : ∀ (g0 g1 : ℝ → ℝ),
      Measurable g0 → (∀ r, 0 ≤ g0 r ∧ g0 r ≤ 1) →
      Measurable g1 → (∀ r, 0 ≤ g1 r ∧ g1 r ≤ 1) →
      let g : ℝ → Fin 2 → ℝ := fun r a => if a = 0 then g0 r else g1 r
      let f : XType → Fin 2 → ℝ := fun x a => g (R x a) a
      IsValidPred f ∧ IsDerivedFromReg R f ∧
      predJoint μ X A Y f 1 0 0 = ∫ r, g0 r * (1 - r) ∂(νa 0) ∧
      predJoint μ X A Y f 1 0 1 = ∫ r, g0 r * r ∂(νa 0) ∧
      predJoint μ X A Y f 1 1 0 = ∫ r, g1 r * (1 - r) ∂(νa 1) ∧
      predJoint μ X A Y f 1 1 1 = ∫ r, g1 r * r ∂(νa 1) := by
    intro g0 g1 hm0 h01_0 hm1 h01_1
    dsimp only
    let g : ℝ → Fin 2 → ℝ := fun r a => if a = 0 then g0 r else g1 r
    let f : XType → Fin 2 → ℝ := fun x a => g (R x a) a
    have hmg : Measurable (Function.uncurry g) :=
      Measurable.ite (measurable_snd (measurableSet_singleton 0))
        (hm0.comp measurable_fst) (hm1.comp measurable_fst)
    have hg_val : IsValidPred g := ⟨hmg, fun r a => by dsimp [g]; split_ifs <;> [exact h01_0 r; exact h01_1 r]⟩
    have hf_val : IsValidPred f :=
      ⟨hmg.comp (hBayes.1.1.prodMk measurable_snd), fun x a => hg_val.2 (R x a) a⟩
    have hmap_int : ∀ (a : Fin 2) (ga : ℝ → ℝ) (hga_m : Measurable ga) (hga01 : ∀ r, 0 ≤ ga r ∧ ga r ≤ 1)
        (ψ : ℝ → ℝ) (hψ : Measurable ψ),
        ∫ ω in {ω | A ω = a}, ga (ra a ω) * ψ (ra a ω) ∂μ = ∫ r, ga r * ψ r ∂(νa a) := by
      intro a ga hga_m _ ψ hψ
      exact (integral_map (hm_ra a).aemeasurable ((hga_m.mul hψ).aestronglyMeasurable)).symm
    have h_a_eq : ∀ (a : Fin 2) (ga : ℝ → ℝ) (hga_m : Measurable ga) (hga01 : ∀ r, 0 ≤ ga r ∧ ga r ≤ 1)
        (hfa : ∀ x, f x a = ga (R x a)),
        predJoint μ X A Y f 1 a 0 = ∫ r, ga r * (1 - r) ∂(νa a) ∧
        predJoint μ X A Y f 1 a 1 = ∫ r, ga r * r ∂(νa a) := by
      intro a ga hga_m hga01 hfa
      constructor
      · have h1 : predJoint μ X A Y f 1 a 0 = ∫ ω in {ω | A ω = a ∧ Y ω = 0}, f (X ω) a ∂μ := by
          simp only [predJoint, omegaPredJoint, ↓reduceIte]
          apply setIntegral_congr_fun ((hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton 0)))
          intro ω hω; exact congrArg (f (X ω)) hω.1
        rw [h1, bayes_opt_y0 μ X A Y R hX hA hY hBayes f hf_val a]
        have heq : (fun ω => f (X ω) a * (1 - R (X ω) a)) = fun ω => ga (ra a ω) * (1 - ra a ω) := by
          ext ω; simp [hfa, ra]
        rw [heq]
        exact hmap_int a ga hga_m hga01 (fun r => 1 - r) (measurable_const.sub measurable_id)
      · have h1 : predJoint μ X A Y f 1 a 1 = ∫ ω in {ω | A ω = a ∧ Y ω = 1}, f (X ω) a ∂μ := by
          simp only [predJoint, omegaPredJoint, ↓reduceIte]
          apply setIntegral_congr_fun ((hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton 1)))
          intro ω hω; exact congrArg (f (X ω)) hω.1
        rw [h1, hBayes.2 f hf_val a]
        have heq : (fun ω => f (X ω) a * R (X ω) a) = fun ω => ga (ra a ω) * ra a ω := by
          ext ω; simp [hfa, ra]
        rw [heq]
        exact hmap_int a ga hga_m hga01 id measurable_id
    have h0 := h_a_eq 0 g0 hm0 h01_0 (fun x => by simp [f, g])
    have h1 := h_a_eq 1 g1 hm1 h01_1 (fun x => by simp [f, g])
    exact ⟨hf_val, ⟨g, hg_val, fun _ _ => rfl⟩, h0.1, h0.2, h1.1, h1.2⟩
  have h_mem_ach : ∀ (f : XType → Fin 2 → ℝ), IsValidPred f →
      ((predJoint μ X A Y f 1 0 0, predJoint μ X A Y f 1 0 1),
       (predJoint μ X A Y f 1 1 0, predJoint μ X A Y f 1 1 1)) ∈
        achievableSet (νa 0) ×ˢ achievableSet (νa 1) := by
    intro f hf
    rcases bayes_sufficiency_derived μ X A Y R hX hBayes f hf with ⟨g, hg, hgeq⟩
    have h0_eq : (predJoint μ X A Y f 1 0 0, predJoint μ X A Y f 1 0 1) ∈ achievableSet (νa 0) := by
      refine ⟨fun r => g r 0, hg.1.comp (measurable_id.prodMk measurable_const),
        fun r => hg.2 r 0, Prod.ext ?_ ?_⟩
      · have h1 : predJoint μ X A Y f 1 0 0 = ∫ ω in {ω | A ω = 0 ∧ Y ω = 0}, f (X ω) 0 ∂μ := by
          simp only [predJoint, omegaPredJoint, ↓reduceIte]
          apply setIntegral_congr_fun ((hA (measurableSet_singleton 0)).inter (hY (measurableSet_singleton 0)))
          intro ω hω; exact congrArg (f (X ω)) hω.1
        rw [h1, bayes_opt_y0 μ X A Y R hX hA hY hBayes f hf 0, ← (hgeq 0).1]
        exact (integral_map (hm_ra 0).aemeasurable
          (((hg.1.comp (measurable_id.prodMk measurable_const)).mul (measurable_const.sub measurable_id)).aestronglyMeasurable)).symm
      · have h1 : predJoint μ X A Y f 1 0 1 = ∫ ω in {ω | A ω = 0 ∧ Y ω = 1}, f (X ω) 0 ∂μ := by
          simp only [predJoint, omegaPredJoint, ↓reduceIte]
          apply setIntegral_congr_fun ((hA (measurableSet_singleton 0)).inter (hY (measurableSet_singleton 1)))
          intro ω hω; exact congrArg (f (X ω)) hω.1
        rw [h1, hBayes.2 f hf 0, ← (hgeq 0).2]
        exact (integral_map (hm_ra 0).aemeasurable
          (((hg.1.comp (measurable_id.prodMk measurable_const)).mul measurable_id).aestronglyMeasurable)).symm
    have h1_eq : (predJoint μ X A Y f 1 1 0, predJoint μ X A Y f 1 1 1) ∈ achievableSet (νa 1) := by
      refine ⟨fun r => g r 1, hg.1.comp (measurable_id.prodMk measurable_const),
        fun r => hg.2 r 1, Prod.ext ?_ ?_⟩
      · have h1 : predJoint μ X A Y f 1 1 0 = ∫ ω in {ω | A ω = 1 ∧ Y ω = 0}, f (X ω) 1 ∂μ := by
          simp only [predJoint, omegaPredJoint, ↓reduceIte]
          apply setIntegral_congr_fun ((hA (measurableSet_singleton 1)).inter (hY (measurableSet_singleton 0)))
          intro ω hω; exact congrArg (f (X ω)) hω.1
        rw [h1, bayes_opt_y0 μ X A Y R hX hA hY hBayes f hf 1, ← (hgeq 1).1]
        exact (integral_map (hm_ra 1).aemeasurable
          (((hg.1.comp (measurable_id.prodMk measurable_const)).mul (measurable_const.sub measurable_id)).aestronglyMeasurable)).symm
      · have h1 : predJoint μ X A Y f 1 1 1 = ∫ ω in {ω | A ω = 1 ∧ Y ω = 1}, f (X ω) 1 ∂μ := by
          simp only [predJoint, omegaPredJoint, ↓reduceIte]
          apply setIntegral_congr_fun ((hA (measurableSet_singleton 1)).inter (hY (measurableSet_singleton 1)))
          intro ω hω; exact congrArg (f (X ω)) hω.1
        rw [h1, hBayes.2 f hf 1, ← (hgeq 1).2]
        exact (integral_map (hm_ra 1).aemeasurable
          (((hg.1.comp (measurable_id.prodMk measurable_const)).mul measurable_id).aestronglyMeasurable)).symm
    exact ⟨h0_eq, h1_eq⟩
  have h00_mem : ((0, 0), (0, 0)) ∈ achievableSet (νa 0) ×ˢ achievableSet (νa 1) := by
    exact ⟨⟨fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, by simp⟩,
           ⟨fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
  have hprod_comp : IsCompact (achievableSet (νa 0) ×ˢ achievableSet (νa 1)) :=
    (hcomp_a 0).prod (hcomp_a 1)
  constructor
  · -- Part 1: Equalized odds
    let FeasEO : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (achievableSet (νa 0) ×ˢ achievableSet (νa 1)) ∩
        {pp | pp.1.1 / cAY 0 0 = pp.2.1 / cAY 1 0 ∧ pp.1.2 / cAY 0 1 = pp.2.2 / cAY 1 1}
    have hne : FeasEO.Nonempty := ⟨((0, 0), (0, 0)), h00_mem, by simp⟩
    have hcl : IsClosed {pp : (ℝ × ℝ) × (ℝ × ℝ) |
        pp.1.1 / cAY 0 0 = pp.2.1 / cAY 1 0 ∧ pp.1.2 / cAY 0 1 = pp.2.2 / cAY 1 1} :=
      (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
    have hcomp : IsCompact FeasEO := hprod_comp.inter_right hcl
    rcases hcomp.exists_isMinOn hne hcont_obj.continuousOn with ⟨⟨⟨x0, y0⟩, ⟨x1, y1⟩⟩, ⟨⟨⟨g0, hm0, h01_0, hxy0⟩, ⟨g1, hm1, h01_1, hxy1⟩⟩, heo0, heo1⟩, hmin⟩
    have hx0 : x0 = ∫ r, g0 r * (1 - r) ∂(νa 0) := congrArg Prod.fst hxy0
    have hy0 : y0 = ∫ r, g0 r * r ∂(νa 0) := congrArg Prod.snd hxy0
    have hx1 : x1 = ∫ r, g1 r * (1 - r) ∂(νa 1) := congrArg Prod.fst hxy1
    have hy1 : y1 = ∫ r, g1 r * r ∂(νa 1) := congrArg Prod.snd hxy1
    rcases h_joint_from_g g0 g1 hm0 h01_0 hm1 h01_1 with ⟨hf_val, hf_der, hj00, hj01, hj10, hj11⟩
    let fstar : XType → Fin 2 → ℝ := fun x a => if a = 0 then g0 (R x a) else g1 (R x a)
    refine ⟨fstar, hf_val, hf_der, ?_, ?_⟩
    · intro y
      rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
      · show predJoint μ X A Y fstar 1 0 0 / cAY 0 0 = predJoint μ X A Y fstar 1 1 0 / cAY 1 0
        rw [hj00, hj10, ← hx0, ← hx1]; exact heo0
      · show predJoint μ X A Y fstar 1 0 1 / cAY 0 1 = predJoint μ X A Y fstar 1 1 1 / cAY 1 1
        rw [hj01, hj11, ← hy0, ← hy1]; exact heo1
    · intro f hf hfeo
      rw [h_loss_eq fstar hf_val, h_loss_eq f hf, hj00, hj01, hj10, hj11, ← hx0, ← hy0, ← hx1, ← hy1]
      exact hmin ⟨h_mem_ach f hf, hfeo 0, hfeo 1⟩
  · -- Part 2: Equal opportunity
    let FeasEOp : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (achievableSet (νa 0) ×ˢ achievableSet (νa 1)) ∩
        {pp | pp.1.2 / cAY 0 1 = pp.2.2 / cAY 1 1}
    have hne : FeasEOp.Nonempty := ⟨((0, 0), (0, 0)), h00_mem, by simp⟩
    have hcl : IsClosed {pp : (ℝ × ℝ) × (ℝ × ℝ) | pp.1.2 / cAY 0 1 = pp.2.2 / cAY 1 1} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have hcomp : IsCompact FeasEOp := hprod_comp.inter_right hcl
    rcases hcomp.exists_isMinOn hne hcont_obj.continuousOn with ⟨⟨⟨x0, y0⟩, ⟨x1, y1⟩⟩, ⟨⟨⟨g0, hm0, h01_0, hxy0⟩, ⟨g1, hm1, h01_1, hxy1⟩⟩, heop⟩, hmin⟩
    have hx0 : x0 = ∫ r, g0 r * (1 - r) ∂(νa 0) := congrArg Prod.fst hxy0
    have hy0 : y0 = ∫ r, g0 r * r ∂(νa 0) := congrArg Prod.snd hxy0
    have hx1 : x1 = ∫ r, g1 r * (1 - r) ∂(νa 1) := congrArg Prod.fst hxy1
    have hy1 : y1 = ∫ r, g1 r * r ∂(νa 1) := congrArg Prod.snd hxy1
    rcases h_joint_from_g g0 g1 hm0 h01_0 hm1 h01_1 with ⟨hf_val, hf_der, hj00, hj01, hj10, hj11⟩
    let fstar : XType → Fin 2 → ℝ := fun x a => if a = 0 then g0 (R x a) else g1 (R x a)
    refine ⟨fstar, hf_val, hf_der, ?_, ?_⟩
    · show predJoint μ X A Y fstar 1 0 1 / cAY 0 1 = predJoint μ X A Y fstar 1 1 1 / cAY 1 1
      rw [hj01, hj11, ← hy0, ← hy1]; exact heop
    · intro f hf hfeop
      rw [h_loss_eq fstar hf_val, h_loss_eq f hf, hj00, hj01, hj10, hj11, ← hx0, ← hy0, ← hx1, ← hy1]
      exact hmin ⟨h_mem_ach f hf, hfeop⟩

-- Section 6 (Proposition 6.1, prop:unident): Scenario I & Scenario II definitions

def pm1 (b : Fin 2) : ℝ := if b = 1 then 1 else -1

noncomputable def logistic (z : ℝ) : ℝ := 1 / (1 + Real.exp (-z))

noncomputable def scen1Weight (y a : Fin 2) : ℝ :=
  (1 / 2) * logistic (2 * pm1 a * pm1 y)

noncomputable def scen2Density (y a : Fin 2) (x3 : ℝ) : ℝ :=
  (1 / 2) *
    (logistic (2 * pm1 a) * gaussianPDFReal (pm1 a + 1) 1 x3 +
     logistic (-2 * pm1 a) * gaussianPDFReal (pm1 a - 1) 1 x3) *
    logistic (2 * pm1 y * x3)

noncomputable def scen1Meas : Measure (Fin 2 × Fin 2 × ℝ) :=
  ∑ y : Fin 2, ∑ a : Fin 2,
    ENNReal.ofReal (scen1Weight y a) • (gaussianReal (pm1 y) 1).map (fun x2 => (y, a, x2))

noncomputable def scen2Meas : Measure (Fin 2 × Fin 2 × ℝ) :=
  ∑ y : Fin 2, ∑ a : Fin 2,
    (volume.withDensity (fun x3 => ENNReal.ofReal (scen2Density y a x3))).map (fun x3 => (y, a, x3))

def scen1Proj (p : Fin 2 × Fin 2 × ℝ) : Fin 2 × Fin 2 × ℝ × ℝ :=
  (p.1, p.2.1, pm1 p.2.1 + p.2.2, p.2.2)

def scen2Proj (p : Fin 2 × Fin 2 × ℝ) : Fin 2 × Fin 2 × ℝ × ℝ :=
  (p.1, p.2.1, p.2.2, p.2.2 - pm1 p.2.1)

def IsThresholdPred {Ω : Type*} (R : Ω → ℝ) (p : Ω → ℝ) : Prop :=
  (∃ t : ℝ, ∀ ω, p ω = if t < R ω then 1 else 0) ∨
  (∀ ω, p ω = 0) ∨
  (∀ ω, p ω = 1)

noncomputable def overallFPR (p : Fin 2 × Fin 2 × ℝ → ℝ) : ℝ :=
  (omegaPredJoint scen1Meas (fun q => q.2.1) (fun q => q.1) p 1 0 0 +
   omegaPredJoint scen1Meas (fun q => q.2.1) (fun q => q.1) p 1 1 0) /
  ((scen1Meas {q : Fin 2 × Fin 2 × ℝ | q.2.1 = 0 ∧ q.1 = 0}).toReal +
   (scen1Meas {q : Fin 2 × Fin 2 × ℝ | q.2.1 = 1 ∧ q.1 = 0}).toReal)

noncomputable def overallTPR (p : Fin 2 × Fin 2 × ℝ → ℝ) : ℝ :=
  (omegaPredJoint scen1Meas (fun q => q.2.1) (fun q => q.1) p 1 0 1 +
   omegaPredJoint scen1Meas (fun q => q.2.1) (fun q => q.1) p 1 1 1) /
  ((scen1Meas {q : Fin 2 × Fin 2 × ℝ | q.2.1 = 0 ∧ q.1 = 1}).toReal +
   (scen1Meas {q : Fin 2 × Fin 2 × ℝ | q.2.1 = 1 ∧ q.1 = 1}).toReal)

-- Proposition 6.1 (prop:unident)
def claim_8 : Prop :=
  -- (1) Identical joint distributions of (Y, A, R*, Rtilde) in Scenarios I and II
  scen1Meas.map scen1Proj = scen2Meas.map scen2Proj ∧
  -- (2) Optimal ROC curves for R* (unconstrained) and Rtilde (equalized odds)
  (∀ p : Fin 2 × Fin 2 × ℝ → ℝ, IsValidOmegaPred p →
    (∃ f : Fin 2 × ℝ → ℝ, Measurable f ∧ ∀ q, p q = f (q.2.1, q.2.2)) →
    ∃ pt : Fin 2 × Fin 2 × ℝ → ℝ, IsValidOmegaPred pt ∧
      IsThresholdPred (fun q => pm1 q.2.1 + q.2.2) pt ∧
      overallFPR pt ≤ overallFPR p ∧ overallTPR p ≤ overallTPR pt) ∧
  (∀ p : Fin 2 × Fin 2 × ℝ → ℝ, IsValidOmegaPred p →
    (∃ f : Fin 2 × ℝ → ℝ, Measurable f ∧ ∀ q, p q = f (q.2.1, q.2.2)) →
    omegaPredEqualizedOdds scen1Meas (fun q => q.2.1) (fun q => q.1) p →
    ∃ pt : Fin 2 × Fin 2 × ℝ → ℝ, IsValidOmegaPred pt ∧
      IsThresholdPred (fun q => q.2.2) pt ∧
      omegaPredEqualizedOdds scen1Meas (fun q => q.2.1) (fun q => q.1) pt ∧
      overallFPR pt ≤ overallFPR p ∧ overallTPR p ≤ overallTPR pt) ∧
  -- (3) For any loss function, an optimal unconstrained classifier is derived from R* by thresholding
  --     and an optimal equalized-odds classifier is derived from Rtilde by thresholding
  (∀ ℓ : Fin 2 → Fin 2 → ℝ,
    (∃ pstar : Fin 2 × Fin 2 × ℝ → ℝ,
      IsValidOmegaPred pstar ∧
      IsThresholdPred (fun q => pm1 q.2.1 + q.2.2) pstar ∧
      ∀ p : Fin 2 × Fin 2 × ℝ → ℝ, IsValidOmegaPred p →
        (∃ f : Fin 2 × ℝ → ℝ, Measurable f ∧ ∀ q, p q = f (q.2.1, q.2.2)) →
        omegaPredLoss scen1Meas (fun q => q.2.1) (fun q => q.1) ℓ pstar ≤
          omegaPredLoss scen1Meas (fun q => q.2.1) (fun q => q.1) ℓ p) ∧
    (∃ ptilde : Fin 2 × Fin 2 × ℝ → ℝ,
      IsValidOmegaPred ptilde ∧
      IsThresholdPred (fun q => q.2.2) ptilde ∧
      omegaPredEqualizedOdds scen1Meas (fun q => q.2.1) (fun q => q.1) ptilde ∧
      ∀ p : Fin 2 × Fin 2 × ℝ → ℝ, IsValidOmegaPred p →
        (∃ f : Fin 2 × ℝ → ℝ, Measurable f ∧ ∀ q, p q = f (q.2.1, q.2.2)) →
        omegaPredEqualizedOdds scen1Meas (fun q => q.2.1) (fun q => q.1) p →
        omegaPredLoss scen1Meas (fun q => q.2.1) (fun q => q.1) ℓ ptilde ≤
          omegaPredLoss scen1Meas (fun q => q.2.1) (fun q => q.1) ℓ p))

-- Verification of Part (1) of Proposition 6.1: exact density & joint distribution identity
lemma scen1_eq_scen2_density (y a : Fin 2) (r : ℝ) :
    scen1Weight y a * gaussianPDFReal (pm1 a + pm1 y) 1 r = scen2Density y a r := by
  simp only [scen1Weight, scen2Density, logistic, gaussianPDFReal_def, NNReal.coe_one,
    mul_one]
  have he2p : 0 < Real.exp 2 := Real.exp_pos 2
  have herp : 0 < Real.exp (2 * r) := Real.exp_pos (2 * r)
  have hp1 : 0 < 1 + (Real.exp 2)⁻¹ := by positivity
  have hp2 : 0 < 1 + Real.exp 2 := by positivity
  have hp3 : 0 < 1 + Real.exp (2 * r) := by positivity
  have hp4 : 0 < 1 + (Real.exp (2 * r))⁻¹ := by positivity
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;>
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
    simp only [pm1, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
  · -- y = -1, a = -1
    have h1 : Real.exp (-(r - (-1 + -1)) ^ 2 / 2) =
        Real.exp (-r ^ 2 / 2) * (Real.exp (2 * r))⁻¹ * (Real.exp 2)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(r - (-1 + 1)) ^ 2 / 2) = Real.exp (-r ^ 2 / 2) := by congr 1; ring
    have h3 : Real.exp (-(r - (-1 - 1)) ^ 2 / 2) =
        Real.exp (-r ^ 2 / 2) * (Real.exp (2 * r))⁻¹ * (Real.exp 2)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h5 : Real.exp (-(2 * -1 * r)) = Real.exp (2 * r) := by congr 1; ring
    have h6 : Real.exp (-(2 * -1 * -1)) = (Real.exp 2)⁻¹ := by rw [← Real.exp_neg]; congr 1; norm_num
    have h7 : Real.exp (-(2 * -1)) = Real.exp 2 := by congr 1; norm_num
    have h8 : Real.exp (-(-2 * -1)) = (Real.exp 2)⁻¹ := by rw [← Real.exp_neg]; congr 1; norm_num
    rw [h1, h2, h3, h5, h6, h7, h8]
    field_simp [he2p.ne', herp.ne', hp1.ne', hp2.ne', hp3.ne']; ring
  · -- y = -1, a = 1
    have h1 : Real.exp (-(r - (1 + -1)) ^ 2 / 2) = Real.exp (-r ^ 2 / 2) := by congr 1; ring
    have h2 : Real.exp (-(r - (1 + 1)) ^ 2 / 2) =
        Real.exp (-r ^ 2 / 2) * Real.exp (2 * r) * (Real.exp 2)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-(r - (1 - 1)) ^ 2 / 2) = Real.exp (-r ^ 2 / 2) := by congr 1; ring
    have h5 : Real.exp (-(2 * -1 * r)) = Real.exp (2 * r) := by congr 1; ring
    have h6 : Real.exp (-(2 * 1 * -1)) = Real.exp 2 := by congr 1; norm_num
    have h7 : Real.exp (-(2 * 1)) = (Real.exp 2)⁻¹ := by rw [← Real.exp_neg]; congr 1; norm_num
    have h8 : Real.exp (-(-2 * 1)) = Real.exp 2 := by congr 1; norm_num
    rw [h1, h2, h3, h5, h6, h7, h8]
    field_simp [he2p.ne', herp.ne', hp1.ne', hp2.ne', hp3.ne']; ring
  · -- y = 1, a = -1
    have h1 : Real.exp (-(r - (-1 + 1)) ^ 2 / 2) = Real.exp (-r ^ 2 / 2) := by congr 1; ring
    have h2 : Real.exp (-(r - (-1 - 1)) ^ 2 / 2) =
        Real.exp (-r ^ 2 / 2) * (Real.exp (2 * r))⁻¹ * (Real.exp 2)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h5 : Real.exp (-(2 * 1 * r)) = (Real.exp (2 * r))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have h6 : Real.exp (-(2 * -1 * 1)) = Real.exp 2 := by congr 1; norm_num
    have h7 : Real.exp (-(2 * -1)) = Real.exp 2 := by congr 1; norm_num
    have h8 : Real.exp (-(-2 * -1)) = (Real.exp 2)⁻¹ := by rw [← Real.exp_neg]; congr 1; norm_num
    rw [h1, h2, h5, h6, h7, h8]
    field_simp [he2p.ne', herp.ne', hp1.ne', hp2.ne', hp4.ne']; ring
  · -- y = 1, a = 1
    have h1 : Real.exp (-(r - (1 + 1)) ^ 2 / 2) =
        Real.exp (-r ^ 2 / 2) * Real.exp (2 * r) * (Real.exp 2)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(r - (1 - 1)) ^ 2 / 2) = Real.exp (-r ^ 2 / 2) := by congr 1; ring
    have h5 : Real.exp (-(2 * 1 * r)) = (Real.exp (2 * r))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have h6 : Real.exp (-(2 * 1 * 1)) = (Real.exp 2)⁻¹ := by rw [← Real.exp_neg]; congr 1; norm_num
    have h7 : Real.exp (-(2 * 1)) = (Real.exp 2)⁻¹ := by rw [← Real.exp_neg]; congr 1; norm_num
    have h8 : Real.exp (-(-2 * 1)) = Real.exp 2 := by congr 1; norm_num
    rw [h1, h2, h5, h6, h7, h8]
    field_simp [he2p.ne', herp.ne', hp1.ne', hp2.ne', hp4.ne']; ring

lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma measure_map_finset_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  ext E hE
  rw [Measure.map_apply hf hE, measure_finset_sum_apply, measure_finset_sum_apply]
  exact Finset.sum_congr rfl fun i _ => (Measure.map_apply hf hE).symm

lemma prop6_1_joint_eq : scen1Meas.map scen1Proj = scen2Meas.map scen2Proj := by
  have hm1 : Measurable scen1Proj :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((((measurable_of_countable pm1).comp (measurable_fst.comp measurable_snd)).add
        (measurable_snd.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
  have hm2 : Measurable scen2Proj :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).sub
          ((measurable_of_countable pm1).comp (measurable_fst.comp measurable_snd)))))
  simp only [scen1Meas, scen2Meas]
  rw [measure_map_finset_sum _ _ hm1, measure_map_finset_sum _ _ hm2]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [measure_map_finset_sum _ _ hm1, measure_map_finset_sum _ _ hm2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.map_smul]
  have hm_emb1 : Measurable (fun x2 : ℝ => (y, a, x2)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hm_emb2 : Measurable (fun x3 : ℝ => (y, a, x3)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  rw [Measure.map_map hm1 hm_emb1, Measure.map_map hm2 hm_emb2]
  have hcomp : scen1Proj ∘ (fun x2 : ℝ => (y, a, x2)) =
      (scen2Proj ∘ (fun x3 : ℝ => (y, a, x3))) ∘ (fun x2 : ℝ => pm1 a + x2) := by
    ext x2 <;> simp [scen1Proj, scen2Proj]
  have hm_proj2 : Measurable (scen2Proj ∘ (fun x3 : ℝ => (y, a, x3))) := hm2.comp hm_emb2
  have hm_add : Measurable (fun x2 : ℝ => pm1 a + x2) := measurable_const.add measurable_id
  rw [hcomp, ← Measure.map_map hm_proj2 hm_add, ← Measure.map_smul]
  congr 1
  have hshift : (gaussianReal (pm1 y) 1).map (fun x2 : ℝ => pm1 a + x2) = gaussianReal (pm1 a + pm1 y) 1 := by
    have h1 := gaussianReal_map_const_add (μ := pm1 y) (v := 1) (pm1 a)
    simpa [add_comm] using h1
  rw [hshift, gaussianReal_of_var_ne_zero (pm1 a + pm1 y) one_ne_zero]
  ext s hs
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext r
  have hw0 : 0 ≤ scen1Weight y a := by unfold scen1Weight logistic; positivity
  · rw [gaussianPDF, ← ENNReal.ofReal_mul hw0, scen1_eq_scen2_density y a r]
  · exact hm_proj2.aemeasurable
  · exact hm1.aemeasurable

-- Helper lemmas for refuting Claim 8 (Proposition 6.1)
lemma scen1Weight_pos (y a : Fin 2) : 0 < scen1Weight y a := by
  unfold scen1Weight logistic; positivity

lemma scen1Weight_sum_a (y : Fin 2) : scen1Weight y 0 + scen1Weight y 1 = 1 / 2 := by
  simp only [scen1Weight, logistic, pm1, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
  have he : 0 < Real.exp 2 := Real.exp_pos 2
  have hp1 : 0 < 1 + Real.exp 2 := by positivity
  have hp2 : 0 < 1 + (Real.exp 2)⁻¹ := by positivity
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;>
    simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
  · have h1 : Real.exp (-(2 * -1 * -1)) = (Real.exp 2)⁻¹ := by rw [← Real.exp_neg]; congr 1; norm_num
    have h2 : Real.exp (-(2 * 1 * -1)) = Real.exp 2 := by congr 1; norm_num
    rw [h1, h2]; field_simp [he.ne', hp1.ne', hp2.ne']; ring
  · have h1 : Real.exp (-(2 * -1 * 1)) = Real.exp 2 := by congr 1; norm_num
    have h2 : Real.exp (-(2 * 1 * 1)) = (Real.exp 2)⁻¹ := by rw [← Real.exp_neg]; congr 1; norm_num
    rw [h1, h2]; field_simp [he.ne', hp1.ne', hp2.ne']; ring

lemma scen1Meas_restrict_cell (a y : Fin 2) :
    scen1Meas.restrict {q : Fin 2 × Fin 2 × ℝ | q.2.1 = a ∧ q.1 = y} =
      ENNReal.ofReal (scen1Weight y a) • (gaussianReal (pm1 y) 1).map (fun x2 => (y, a, x2)) := by
  ext s hs
  have hcell : MeasurableSet {q : Fin 2 × Fin 2 × ℝ | q.2.1 = a ∧ q.1 = y} :=
    ((measurable_fst.comp measurable_snd) (measurableSet_singleton a)).inter
      (measurable_fst (measurableSet_singleton y))
  rw [Measure.restrict_apply hs, scen1Meas, measure_finset_sum_apply]
  have hterm : ∀ y' a' : Fin 2,
      (ENNReal.ofReal (scen1Weight y' a') • (gaussianReal (pm1 y') 1).map (fun x2 => (y', a', x2)))
        (s ∩ {q : Fin 2 × Fin 2 × ℝ | q.2.1 = a ∧ q.1 = y}) =
      if y' = y ∧ a' = a then
        (ENNReal.ofReal (scen1Weight y a) • (gaussianReal (pm1 y) 1).map (fun x2 => (y, a, x2))) s
      else 0 := by
    intro y' a'
    have hm_emb : Measurable (fun x2 : ℝ => (y', a', x2)) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    split_ifs with hya
    · rcases hya with ⟨rfl, rfl⟩
      rw [smul_apply, smul_apply, Measure.map_apply hm_emb (hs.inter hcell), Measure.map_apply hm_emb hs]
      congr 2; ext x2; simp
    · rw [smul_apply, Measure.map_apply hm_emb (hs.inter hcell)]
      have hemp : (fun x2 : ℝ => (y', a', x2)) ⁻¹' (s ∩ {q : Fin 2 × Fin 2 × ℝ | q.2.1 = a ∧ q.1 = y}) = ∅ := by
        ext x2; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, ha', hy'⟩; exact hya ⟨hy', ha'⟩
      rw [hemp, measure_empty, smul_zero]
  simp only [measure_finset_sum_apply, hterm]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne; simp [hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro y' _ hne; simp [hne]
  · intro hy; exact absurd (Finset.mem_univ y) hy

lemma scen1Meas_cell_toReal (a y : Fin 2) :
    (scen1Meas {q : Fin 2 × Fin 2 × ℝ | q.2.1 = a ∧ q.1 = y}).toReal = scen1Weight y a := by
  have h1 : scen1Meas {q : Fin 2 × Fin 2 × ℝ | q.2.1 = a ∧ q.1 = y} =
      (scen1Meas.restrict {q : Fin 2 × Fin 2 × ℝ | q.2.1 = a ∧ q.1 = y}) Set.univ := by
    rw [Measure.restrict_apply_univ]
  have hm_emb : Measurable (fun x2 : ℝ => (y, a, x2)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  rw [h1, scen1Meas_restrict_cell a y, smul_apply, smul_eq_mul,
    Measure.map_apply hm_emb MeasurableSet.univ,
    Set.preimage_univ, measure_univ, mul_one, ENNReal.toReal_ofReal (scen1Weight_pos y a).le]

lemma scen1_predJoint_of_x2 (h : ℝ → ℝ) (hm : Measurable h)
    (a y : Fin 2) :
    omegaPredJoint scen1Meas (fun q => q.2.1) (fun q => q.1) (fun q => h q.2.2) 1 a y =
      scen1Weight y a * ∫ x, h x * gaussianPDFReal (pm1 y) 1 x ∧
    omegaPredJoint scen1Meas (fun q => q.2.1) (fun q => q.1) (fun q => h q.2.2) 0 a y =
      scen1Weight y a * ∫ x, (1 - h x) * gaussianPDFReal (pm1 y) 1 x := by
  have hcell_int : ∀ (u : ℝ → ℝ), Measurable u →
      ∫ q in {q : Fin 2 × Fin 2 × ℝ | q.2.1 = a ∧ q.1 = y}, u q.2.2 ∂scen1Meas =
        scen1Weight y a * ∫ x, u x * gaussianPDFReal (pm1 y) 1 x := by
    intro u hu
    rw [scen1Meas_restrict_cell a y, integral_smul_measure, ENNReal.toReal_ofReal (scen1Weight_pos y a).le,
      smul_eq_mul]
    congr 1
    have hm_emb : Measurable (fun x2 : ℝ => (y, a, x2)) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    rw [integral_map hm_emb.aemeasurable (f := fun q : Fin 2 × Fin 2 × ℝ => u q.2.2) (hu.comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable]
    simp only
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1; ext x; simp [smul_eq_mul, mul_comm]
  constructor
  · simp only [omegaPredJoint, ↓reduceIte]; exact hcell_int h hm
  · simp only [omegaPredJoint, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
    exact hcell_int (fun x => 1 - h x) (measurable_const.sub hm)

lemma scen1_eo_of_x2 (h : ℝ → ℝ) (hm : Measurable h) :
    omegaPredEqualizedOdds scen1Meas (fun q => q.2.1) (fun q => q.1) (fun q => h q.2.2) := by
  intro y
  rw [(scen1_predJoint_of_x2 h hm 0 y).1, (scen1_predJoint_of_x2 h hm 1 y).1,
    scen1Meas_cell_toReal 0 y, scen1Meas_cell_toReal 1 y]
  have h0 : scen1Weight y 0 ≠ 0 := (scen1Weight_pos y 0).ne'
  have h1 : scen1Weight y 1 ≠ 0 := (scen1Weight_pos y 1).ne'
  rw [mul_div_cancel_left₀ _ h0, mul_div_cancel_left₀ _ h1]

lemma integral_gaussianPDFReal_one (μ : ℝ) : ∫ x, gaussianPDFReal μ 1 x = 1 := by
  have h := integral_gaussianReal_eq_integral_smul (μ := μ) (v := 1) (f := fun _ : ℝ => (1 : ℝ)) one_ne_zero
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h
  exact h.symm

lemma scen1_flipLoss_of_x2 (h : ℝ → ℝ) (hm : Measurable h) (h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    omegaPredLoss scen1Meas (fun q => q.2.1) (fun q => q.1) (fun y' y => if y' = y then 1 else 0)
      (fun q => h q.2.2) =
    (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∫ x, h x * (gaussianPDFReal 1 1 x - gaussianPDFReal (-1) 1 x) := by
  have hint_m : ∀ μ : ℝ, Integrable (fun x => h x * gaussianPDFReal μ 1 x) volume := fun μ => by
    apply (integrable_gaussianPDFReal μ 1).mono' (hm.mul (measurable_gaussianPDFReal μ 1)).aestronglyMeasurable
    filter_upwards with x
    simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg (h01 x).1, abs_of_nonneg (gaussianPDFReal_nonneg μ 1 x)]
    nlinarith [(h01 x).2, gaussianPDFReal_nonneg μ 1 x]
  have h0_split : ∫ x, (1 - h x) * gaussianPDFReal (-1) 1 x =
      1 - ∫ x, h x * gaussianPDFReal (-1) 1 x := by
    have heq : (fun x => (1 - h x) * gaussianPDFReal (-1) 1 x) =
        fun x => gaussianPDFReal (-1) 1 x - h x * gaussianPDFReal (-1) 1 x := by ext x; ring
    rw [heq, integral_sub (integrable_gaussianPDFReal (-1) 1) (hint_m (-1)), integral_gaussianPDFReal_one]
  have hdiff : ∫ x, h x * (gaussianPDFReal 1 1 x - gaussianPDFReal (-1) 1 x) =
      (∫ x, h x * gaussianPDFReal 1 1 x) - ∫ x, h x * gaussianPDFReal (-1) 1 x := by
    have heq : (fun x => h x * (gaussianPDFReal 1 1 x - gaussianPDFReal (-1) 1 x)) =
        fun x => h x * gaussianPDFReal 1 1 x - h x * gaussianPDFReal (-1) 1 x := by ext x; ring
    rw [heq, integral_sub (hint_m 1) (hint_m (-1))]
  simp only [omegaPredLoss, jointLoss, Fin.sum_univ_two,
    (scen1_predJoint_of_x2 h hm 0 0).1, (scen1_predJoint_of_x2 h hm 0 0).2,
    (scen1_predJoint_of_x2 h hm 1 0).1, (scen1_predJoint_of_x2 h hm 1 0).2,
    (scen1_predJoint_of_x2 h hm 0 1).1, (scen1_predJoint_of_x2 h hm 0 1).2,
    (scen1_predJoint_of_x2 h hm 1 1).1, (scen1_predJoint_of_x2 h hm 1 1).2,
    pm1, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  simp only [one_mul, zero_mul, add_zero, zero_add]
  rw [h0_split, hdiff]
  have hs0 := scen1Weight_sum_a 0
  have hs1 := scen1Weight_sum_a 1
  linear_combination (1 - ∫ x, h x * gaussianPDFReal (-1) 1 x) * hs0 +
    (∫ x, h x * gaussianPDFReal 1 1 x) * hs1

-- Refutation of Proposition 6.1 (prop:unident)
theorem refute_claim_8 : ¬ claim_8 := by
  intro hclaim
  let ℓ : Fin 2 → Fin 2 → ℝ := fun y' y => if y' = y then 1 else 0
  rcases (hclaim.2.2.2 ℓ).2 with ⟨ptilde, hpt_val, hpt_thresh, _, hpt_min⟩
  let g : ℝ → ℝ := fun x => gaussianPDFReal 1 1 x - gaussianPDFReal (-1) 1 x
  have hg_int : Integrable g volume :=
    (integrable_gaussianPDFReal 1 1).sub (integrable_gaussianPDFReal (-1) 1)
  have hg_odd : ∀ x : ℝ, g (-x) = -g x := by
    intro x
    simp only [g, gaussianPDFReal_def, NNReal.coe_one, mul_one]
    have h1 : -((-x - 1) ^ 2) / 2 = -((x - -1) ^ 2) / 2 := by ring
    have h2 : -((-x - -1) ^ 2) / 2 = -((x - 1) ^ 2) / 2 := by ring
    rw [h1, h2]; ring
  have hg_pos : ∀ x : ℝ, 0 < x → 0 < g x := by
    intro x hx
    simp only [g, gaussianPDFReal_def, NNReal.coe_one, mul_one]
    have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have hexp : Real.exp (-(x - -1) ^ 2 / 2) < Real.exp (-(x - 1) ^ 2 / 2) := by
      apply Real.exp_lt_exp.mpr; nlinarith
    nlinarith
  have hg_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hpos
    · have h0 := hg_odd 0; rw [neg_zero] at h0; linarith
    · exact (hg_pos x hpos).le
  -- Step 1: Anti-threshold h_anti(x) = 1{x < 0} is equalized-odds and has loss < 1/2
  let h_anti : ℝ → ℝ := fun x => if x < 0 then 1 else 0
  have h_anti_m : Measurable h_anti := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have h_anti_01 : ∀ x, 0 ≤ h_anti x ∧ h_anti x ≤ 1 := fun x => by dsimp [h_anti]; split_ifs <;> norm_num
  have h_anti_valid : IsValidOmegaPred (fun q : Fin 2 × Fin 2 × ℝ => h_anti q.2.2) :=
    ⟨h_anti_m.comp (measurable_snd.comp measurable_snd), fun q => h_anti_01 q.2.2⟩
  have h_anti_feat : ∃ f : Fin 2 × ℝ → ℝ, Measurable f ∧ ∀ q : Fin 2 × Fin 2 × ℝ, h_anti q.2.2 = f (q.2.1, q.2.2) :=
    ⟨fun p => h_anti p.2, h_anti_m.comp measurable_snd, fun _ => rfl⟩
  have h_anti_eo : omegaPredEqualizedOdds scen1Meas (fun q => q.2.1) (fun q => q.1) (fun q => h_anti q.2.2) :=
    scen1_eo_of_x2 h_anti h_anti_m
  have h_anti_lt : omegaPredLoss scen1Meas (fun q => q.2.1) (fun q => q.1) ℓ (fun q => h_anti q.2.2) < 1 / 2 := by
    rw [scen1_flipLoss_of_x2 h_anti h_anti_m h_anti_01]
    have hneg_int : ∫ x, h_anti x * g x < 0 := by
      have hind : (fun x => h_anti x * g x) = Set.indicator (Set.Iio 0) g := by
        ext x; simp only [h_anti, Set.indicator_apply, Set.mem_Iio]; split_ifs <;> ring
      rw [hind, integral_indicator measurableSet_Iio]
      -- Show ∫ x in Iio 0, (-g x) > 0 by restricting to [-2, -1]
      have hpos_neg : 0 < ∫ x in Set.Iio (0 : ℝ), (-g x) := by
        let c0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-1 / 2) - Real.exp (-2))
        have hc0 : 0 < c0 := by
          dsimp [c0]
          have h1 : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
          have h2 : Real.exp (-2) < Real.exp (-1 / 2) := Real.exp_lt_exp.mpr (by norm_num)
          nlinarith
        have hbox : c0 ≤ ∫ x in Set.Icc (-2 : ℝ) (-1), (-g x) := by
          have hmono : ∫ _ in Set.Icc (-2 : ℝ) (-1), c0 ≤ ∫ x in Set.Icc (-2 : ℝ) (-1), (-g x) := by
            apply setIntegral_mono_on (integrableOn_const (by simp)) (hg_int.neg.integrableOn) measurableSet_Icc
            intro x hx
            simp only [Set.mem_Icc] at hx
            have hneg_g : -g x = (Real.sqrt (2 * Real.pi))⁻¹ *
                (Real.exp (-(x - -1) ^ 2 / 2) - Real.exp (-(x - 1) ^ 2 / 2)) := by
              simp only [g, gaussianPDFReal_def, NNReal.coe_one, mul_one]; ring
            dsimp only [Pi.neg_apply]
            rw [hneg_g]
            have h1 : Real.exp (-1 / 2) ≤ Real.exp (-(x - -1) ^ 2 / 2) :=
              Real.exp_le_exp.mpr (by nlinarith)
            have h2 : Real.exp (-(x - 1) ^ 2 / 2) ≤ Real.exp (-2) :=
              Real.exp_le_exp.mpr (by nlinarith)
            have hs : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
            dsimp [c0]; nlinarith
          have hconst : ∫ _ in Set.Icc (-2 : ℝ) (-1), c0 = c0 := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc]
            norm_num
          linarith
        have hsub : Set.Icc (-2 : ℝ) (-1) ⊆ Set.Iio (0 : ℝ) := by
          intro x hx; simp only [Set.mem_Icc, Set.mem_Iio] at hx ⊢; linarith
        have hle_set : ∫ x in Set.Icc (-2 : ℝ) (-1), (-g x) ≤ ∫ x in Set.Iio (0 : ℝ), (-g x) := by
          apply setIntegral_mono_set hg_int.neg.integrableOn
          · filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
            have hpos := hg_pos (-x) (by simp only [Set.mem_Iio] at hx; linarith)
            rw [hg_odd x] at hpos; dsimp only [Pi.zero_apply, Pi.neg_apply]; linarith
          · exact Filter.Eventually.of_forall (fun x hx => hsub hx)
        linarith
      have hneg_eq : ∫ x in Set.Iio (0 : ℝ), (-g x) = -(∫ x in Set.Iio (0 : ℝ), g x) :=
        integral_neg g
      linarith
    linarith
  -- Step 2: Every threshold predictor of Rtilde = x2 has loss ≥ 1/2
  have hpt_ge : 1 / 2 ≤ omegaPredLoss scen1Meas (fun q => q.2.1) (fun q => q.1) ℓ ptilde := by
    rcases hpt_thresh with ⟨t, ht⟩ | h0 | h1
    · let h_t : ℝ → ℝ := fun x => if t < x then 1 else 0
      have h_t_m : Measurable h_t := Measurable.ite measurableSet_Ioi measurable_const measurable_const
      have h_t_01 : ∀ x, 0 ≤ h_t x ∧ h_t x ≤ 1 := fun x => by dsimp [h_t]; split_ifs <;> norm_num
      have hpt_eq : ptilde = fun q => h_t q.2.2 := funext ht
      rw [hpt_eq, scen1_flipLoss_of_x2 h_t h_t_m h_t_01]
      have hnonneg_int : 0 ≤ ∫ x, h_t x * g x := by
        have hind : (fun x => h_t x * g x) = Set.indicator (Set.Ioi t) g := by
          ext x; simp only [h_t, Set.indicator_apply, Set.mem_Ioi]; split_ifs <;> ring
        rw [hind, integral_indicator measurableSet_Ioi]
        by_cases ht0 : 0 ≤ t
        · exact setIntegral_nonneg measurableSet_Ioi (fun x hx => hg_nonneg x (le_trans ht0 hx.le))
        · have ht_lt : t < 0 := not_le.mp ht0
          have hunion : Set.Ioi t = Set.Ioc t (-t) ∪ Set.Ioi (-t) := by
            ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
            constructor
            · intro h; by_cases hx : x ≤ -t; exact Or.inl ⟨h, hx⟩; exact Or.inr (not_le.mp hx)
            · rintro (⟨h, _⟩ | h); exact h; linarith
          have hdisj : Disjoint (Set.Ioc t (-t)) (Set.Ioi (-t)) := by
            rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_Ioc, Set.mem_Ioi] at hx1 hx2; linarith
          rw [hunion, setIntegral_union hdisj measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn]
          have hzero : ∫ x in Set.Ioc t (-t), g x = 0 := by
            rw [← intervalIntegral.integral_of_le (by linarith : t ≤ -t)]
            have hcomp := intervalIntegral.integral_comp_neg (a := t) (b := -t) g
            simp only [neg_neg] at hcomp
            have hneg_fn : (fun x => g (-x)) = fun x => -g x := funext hg_odd
            rw [hneg_fn, intervalIntegral.integral_neg] at hcomp
            linarith
          have htail : 0 ≤ ∫ x in Set.Ioi (-t), g x :=
            setIntegral_nonneg measurableSet_Ioi (fun x hx => hg_nonneg x (by simp only [Set.mem_Ioi] at hx; linarith))
          linarith
      linarith
    · have hpt_eq : ptilde = fun _ => (0 : ℝ) := funext h0
      rw [hpt_eq, scen1_flipLoss_of_x2 (fun _ => 0) measurable_const (fun _ => ⟨le_rfl, zero_le_one⟩)]
      simp
    · have hpt_eq : ptilde = fun _ => (1 : ℝ) := funext h1
      rw [hpt_eq, scen1_flipLoss_of_x2 (fun _ => 1) measurable_const (fun _ => ⟨zero_le_one, le_rfl⟩)]
      have heq0 : ∫ x, (1 : ℝ) * (gaussianPDFReal 1 1 x - gaussianPDFReal (-1) 1 x) = 0 := by
        simp only [one_mul]
        rw [integral_sub (integrable_gaussianPDFReal 1 1) (integrable_gaussianPDFReal (-1) 1),
          integral_gaussianPDFReal_one, integral_gaussianPDFReal_one, sub_self]
      rw [heq0]; norm_num
  have hle := hpt_min (fun q => h_anti q.2.2) h_anti_valid h_anti_feat h_anti_eo
  linarith

end Audit.A3504
