import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555

open scoped Classical ENNReal
open MeasureTheory

noncomputable def prodMeas {V : Type} [MeasurableSpace V] (μ : Measure V)
    {h : ℕ} (W : Fin h → Set V) : ℝ :=
  ∏ i : Fin h, (μ (W i)).toReal

noncomputable def nuMeas {V : Type} [MeasurableSpace V] (μ : Measure V)
    {h : ℕ} (E : Set (Finset V)) (W : Fin h → Set V) : ℝ :=
  ((Measure.pi (fun _ : Fin h => μ))
    {v : Fin h → V | (∀ i, v i ∈ W i) ∧ Finset.univ.image v ∈ E}).toReal

noncomputable def edgeDensity {V : Type} [MeasurableSpace V] (μ : Measure V)
    {h : ℕ} (E : Set (Finset V)) (W : Fin h → Set V) : ℝ :=
  nuMeas μ E W / prodMeas μ W

def IsSuperregular {V : Type} [MeasurableSpace V] (μ : Measure V)
    {h : ℕ} (E : Set (Finset V)) (X : Fin h → Set V) (γ δ : ℝ) : Prop :=
  ∀ Y : Fin h → Set V,
    (∀ i, MeasurableSet (Y i)) →
    (∀ i, Y i ⊆ X i) →
    prodMeas μ Y ≥ γ * prodMeas μ X →
    edgeDensity μ E Y ≥ δ

/-- Lemma 6.3 (as printed, with swapped (delta, gamma)-superregularity parameters). -/
def claim_1 : Prop :=
  ∀ (V : Type) [MeasurableSpace V] (μ : Measure V)
    [IsFiniteMeasure μ] [NoAtoms μ]
    (h : ℕ), 1 ≤ h →
    ∀ (E : Set (Finset V)),
      (∀ e ∈ E, e.card = h) →
      MeasurableSet {v : Fin h → V | Finset.univ.image v ∈ E} →
      ∀ (W : Fin h → Set V),
        (∀ i, MeasurableSet (W i)) →
        Pairwise (Function.onFun Disjoint W) →
        (∀ i, 0 < (μ (W i)).toReal) →
        ∀ (δ γ : ℝ), 0 < δ → 0 < γ → γ < 1 →
          let c := edgeDensity μ E W
          ¬ IsSuperregular μ E W δ γ →
          ∃ Z : Fin h → Set V,
            (∀ i, MeasurableSet (Z i)) ∧
            (∀ i, Z i ⊆ W i) ∧
            prodMeas μ Z ≥ (δ * γ / (2 : ℝ) ^ h) * prodMeas μ W ∧
            edgeDensity μ E Z ≥ c + (c - 2 * δ) * (γ / (1 - γ))

/-! Refutation of claim_1 (Lemma 6.3) -/

lemma noAtoms_volume_restrict_Icc :
    NoAtoms ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 2)) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 2)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Measure.restrict_apply_univ, Real.volume_Icc]
  rw [noAtoms_iff_forall_exists]
  intro s hs hμs
  have hμs_ne_top : μ s ≠ ⊤ := measure_ne_top μ s
  have hμs_pos : 0 < (μ s).toReal := ENNReal.toReal_pos hμs.ne' hμs_ne_top
  let f : ℝ → ℝ := fun x => (μ (s ∩ Set.Iic x)).toReal
  have hf_lip : ∀ x y : ℝ, x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ y - x := by
    intro x y hxy
    have hsplit : s ∩ Set.Iic y = (s ∩ Set.Iic x) ∪ (s ∩ Set.Ioc x y) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ⟨hzs, hzy⟩
        by_cases hzx : z ≤ x
        · exact Or.inl ⟨hzs, hzx⟩
        · exact Or.inr ⟨hzs, lt_of_not_ge hzx, hzy⟩
      · rintro (⟨hzs, hzx⟩ | ⟨hzs, _, hzy⟩)
        · exact ⟨hzs, hzx.trans hxy⟩
        · exact ⟨hzs, hzy⟩
    have hdisj : Disjoint (s ∩ Set.Iic x) (s ∩ Set.Ioc x y) := by
      rw [Set.disjoint_left]
      intro z h1 h2
      have h1' : z ≤ x := h1.2
      have h2' : x < z := h2.2.1
      linarith
    have hmeas : MeasurableSet (s ∩ Set.Ioc x y) := hs.inter measurableSet_Ioc
    have hadd : μ (s ∩ Set.Iic y) = μ (s ∩ Set.Iic x) + μ (s ∩ Set.Ioc x y) := by
      rw [hsplit, measure_union hdisj hmeas]
    have haddR : f y = f x + (μ (s ∩ Set.Ioc x y)).toReal := by
      dsimp [f]
      rw [hadd, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    have hle_vol : μ (s ∩ Set.Ioc x y) ≤ volume (Set.Ioc x y) := by
      calc μ (s ∩ Set.Ioc x y) ≤ μ (Set.Ioc x y) := measure_mono Set.inter_subset_right
        _ ≤ volume (Set.Ioc x y) := Measure.restrict_le_self _
    have hvolR : (μ (s ∩ Set.Ioc x y)).toReal ≤ y - x := by
      have h1 := ENNReal.toReal_mono (by simp [Real.volume_Ioc]) hle_vol
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at h1
      exact h1
    refine ⟨?_, ?_⟩
    · linarith [ENNReal.toReal_nonneg (a := μ (s ∩ Set.Ioc x y))]
    · linarith
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with hxy | hyx
    · obtain ⟨h1, h2⟩ := hf_lip x y hxy
      rw [abs_of_nonneg h1]
      have : y - x < ε := by linarith [abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith
    · obtain ⟨h1, h2⟩ := hf_lip y x hyx
      rw [abs_sub_comm, abs_of_nonneg h1]
      have : x - y < ε := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hy
        exact hy
      linarith
  have hf_neg1 : f (-1) = 0 := by
    have hempty : (s ∩ Set.Iic (-1 : ℝ)) ∩ Set.Icc (0 : ℝ) 2 = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h1⟩, h2, _⟩
      linarith
    dsimp [f, μ]
    rw [Measure.restrict_apply (hs.inter measurableSet_Iic), hempty, measure_empty]
    simp
  have hf_two : f 2 = (μ s).toReal := by
    have heq : (s ∩ Set.Iic (2 : ℝ)) ∩ Set.Icc (0 : ℝ) 2 = s ∩ Set.Icc (0 : ℝ) 2 := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨⟨hzs, _⟩, h0, h2⟩; exact ⟨hzs, h0, h2⟩
      · rintro ⟨hzs, h0, h2⟩; exact ⟨⟨hzs, h2⟩, h0, h2⟩
    dsimp [f, μ]
    rw [Measure.restrict_apply (hs.inter measurableSet_Iic), heq, ← Measure.restrict_apply hs]
  have hmem : (μ s).toReal / 2 ∈ Set.Icc (f (-1)) (f 2) := by
    rw [hf_neg1, hf_two]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨c, _, hfc⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 2) hf_cont.continuousOn hmem
  refine ⟨s ∩ Set.Iic c, Set.inter_subset_left, hs.inter measurableSet_Iic, ?_, ?_⟩
  · have hpos : 0 < (μ (s ∩ Set.Iic c)).toReal := by dsimp [f] at hfc; linarith
    by_contra hle
    have h0 : μ (s ∩ Set.Iic c) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    rw [h0, ENNReal.toReal_zero] at hpos
    linarith
  · have hltR : (μ (s ∩ Set.Iic c)).toReal < (μ s).toReal := by dsimp [f] at hfc; linarith
    exact (ENNReal.toReal_lt_toReal (measure_ne_top μ _) hμs_ne_top).mp hltR

lemma edgeDensity_le_one {V : Type} [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ]
    {h : ℕ} (E : Set (Finset V)) (Z : Fin h → Set V)
    (hZ : 0 < prodMeas μ Z) :
    edgeDensity μ E Z ≤ 1 := by
  unfold edgeDensity
  rw [div_le_one hZ]
  unfold nuMeas prodMeas
  have hsub : {v : Fin h → V | (∀ i, v i ∈ Z i) ∧ Finset.univ.image v ∈ E} ⊆ Set.univ.pi Z := by
    intro v hv i _
    exact hv.1 i
  have hmono : (Measure.pi (fun _ : Fin h => μ))
      {v : Fin h → V | (∀ i, v i ∈ Z i) ∧ Finset.univ.image v ∈ E} ≤
      (Measure.pi (fun _ : Fin h => μ)) (Set.univ.pi Z) :=
    measure_mono hsub
  rw [Measure.pi_pi] at hmono
  have htop : (∏ i : Fin h, μ (Z i)) ≠ ⊤ :=
    ENNReal.prod_ne_top (fun i _ => measure_ne_top μ (Z i))
  have hR := ENNReal.toReal_mono htop hmono
  rwa [ENNReal.toReal_prod] at hR

theorem refute_claim_1 : ¬ claim_1 := by
  intro hclaim
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 2)
  haveI hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Measure.restrict_apply_univ, Real.volume_Icc]
  haveI hnoa : NoAtoms μ := noAtoms_volume_restrict_Icc
  let W : Fin 2 → Set ℝ := fun i => if i = 0 then Set.Ico 0 1 else Set.Icc 1 2
  let E : Set (Finset ℝ) :=
    {e | e.card = 2 ∧ ∃ x ∈ Set.Ico (0 : ℝ) (1 / 2), ∃ y ∈ Set.Icc (1 : ℝ) 2, e = {x, y}}
  have hEcard : ∀ e ∈ E, e.card = 2 := fun _ he => he.1
  have hEset : {v : Fin 2 → ℝ | Finset.univ.image v ∈ E} =
      (Set.univ.pi fun i : Fin 2 => if i = 0 then Set.Ico (0 : ℝ) (1 / 2) else Set.Icc (1 : ℝ) 2) ∪
      (Set.univ.pi fun i : Fin 2 => if i = 0 then Set.Icc (1 : ℝ) 2 else Set.Ico (0 : ℝ) (1 / 2)) := by
    ext v
    have himg : Finset.univ.image v = {v 0, v 1} := by
      ext z; simp [Fin.exists_fin_two, eq_comm]
    simp only [Set.mem_setOf_eq, himg, Set.mem_union, Set.mem_pi, Set.mem_univ, true_implies,
      Fin.forall_fin_two, ite_true, ite_false, show (1 : Fin 2) ≠ 0 by decide, E]
    constructor
    · rintro ⟨_, x, hx, y, hy, heq⟩
      have h0mem : v 0 ∈ ({x, y} : Finset ℝ) := by rw [← heq]; simp
      have h1mem : v 1 ∈ ({x, y} : Finset ℝ) := by rw [← heq]; simp
      have hxmem : x ∈ ({v 0, v 1} : Finset ℝ) := by rw [heq]; simp
      have hymem : y ∈ ({v 0, v 1} : Finset ℝ) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem h1mem hxmem hymem
      have hne : x ≠ y := by intro hxy; subst hxy; linarith [hx.2, hy.1]
      rcases h0mem with h0x | h0y
      · rcases h1mem with h1x | h1y
        · rcases hymem with rfl | rfl
          · exact absurd h0x.symm hne
          · exact absurd h1x.symm hne
        · exact Or.inl ⟨h0x ▸ hx, h1y ▸ hy⟩
      · rcases h1mem with h1x | h1y
        · exact Or.inr ⟨h0y ▸ hy, h1x ▸ hx⟩
        · rcases hxmem with rfl | rfl
          · exact absurd h0y hne
          · exact absurd h1y hne
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · have hne : v 0 ≠ v 1 := by intro heq; linarith [h0.2, h1.1, heq]
        exact ⟨Finset.card_pair hne, v 0, h0, v 1, h1, rfl⟩
      · have hne : v 0 ≠ v 1 := by intro heq; linarith [h1.2, h0.1, heq]
        exact ⟨Finset.card_pair hne, v 1, h1, v 0, h0, Finset.pair_comm (v 0) (v 1)⟩
  have hEmeas : MeasurableSet {v : Fin 2 → ℝ | Finset.univ.image v ∈ E} := by
    rw [hEset]
    refine MeasurableSet.union ?_ ?_
    · refine MeasurableSet.univ_pi fun i => ?_
      fin_cases i <;> simp [measurableSet_Ico, measurableSet_Icc]
    · refine MeasurableSet.univ_pi fun i => ?_
      fin_cases i <;> simp [measurableSet_Ico, measurableSet_Icc]
  have hWmeas : ∀ i : Fin 2, MeasurableSet (W i) := by
    intro i; fin_cases i <;> simp [W, measurableSet_Ico, measurableSet_Icc]
  have hWdisj : Pairwise (Function.onFun Disjoint W) := by
    intro i j hij
    dsimp only [Function.onFun]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [Set.disjoint_left]; intro x hx1 hx2; simp [W] at hx1 hx2; linarith
    · rw [Set.disjoint_left]; intro x hx1 hx2; simp [W] at hx1 hx2; linarith
    · exact absurd rfl hij
  have hμW0 : (μ (W 0)).toReal = 1 := by
    have hsub : Set.Ico (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 2 := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    simp only [W, ite_true, μ, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr hsub, Real.volume_Ico]
    norm_num
  have hμW1 : (μ (W 1)).toReal = 1 := by
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Icc (0 : ℝ) 2 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
    simp only [W, show (1 : Fin 2) ≠ 0 by decide, ite_false, μ,
      Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub, Real.volume_Icc]
    norm_num
  have hWpos : ∀ i : Fin 2, 0 < (μ (W i)).toReal := by
    intro i; fin_cases i <;> simp [hμW0, hμW1]
  have hprodW : prodMeas μ W = 1 := by
    simp [prodMeas, Fin.prod_univ_two, hμW0, hμW1]
  have hnuW : nuMeas μ E W = 1 / 2 := by
    have hset : {v : Fin 2 → ℝ | (∀ i, v i ∈ W i) ∧ Finset.univ.image v ∈ E} =
        Set.univ.pi (fun i : Fin 2 => if i = 0 then Set.Ico (0 : ℝ) (1 / 2) else Set.Icc (1 : ℝ) 2) := by
      ext v
      change ((∀ i, v i ∈ W i) ∧ v ∈ {v : Fin 2 → ℝ | Finset.univ.image v ∈ E}) ↔ _
      rw [hEset]
      simp only [Set.mem_union, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two,
        W, ite_true, ite_false, show (1 : Fin 2) ≠ 0 by decide]
      constructor
      · rintro ⟨⟨hw0, hw1⟩, ⟨h0, h1⟩ | ⟨h0, _⟩⟩
        · exact ⟨h0, h1⟩
        · linarith [hw0.2, h0.1]
      · rintro ⟨h0, h1⟩
        exact ⟨⟨⟨h0.1, by linarith [h0.2]⟩, h1⟩, Or.inl ⟨h0, h1⟩⟩
    unfold nuMeas
    rw [hset, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
    have h0 : (μ (Set.Ico (0 : ℝ) (1 / 2))).toReal = 1 / 2 := by
      have hsub : Set.Ico (0 : ℝ) (1 / 2) ⊆ Set.Icc (0 : ℝ) 2 :=
        fun x hx => ⟨hx.1, by linarith [hx.2]⟩
      simp only [μ, Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub,
        Real.volume_Ico]
      norm_num
    have h1 : (μ (Set.Icc (1 : ℝ) 2)).toReal = 1 := by
      simpa [W] using hμW1
    simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rw [h0, h1]
    norm_num
  have hdensW : edgeDensity μ E W = 1 / 2 := by
    simp [edgeDensity, hnuW, hprodW]
  have hnot_sup : ¬ IsSuperregular μ E W (1 / 10) (9 / 10) := by
    intro hsup
    have h1 := hsup W hWmeas (fun _ => Set.Subset.rfl) (by rw [hprodW]; norm_num)
    rw [hdensW] at h1
    norm_num at h1
  obtain ⟨Z, _, _, hZprod, hZdens⟩ :=
    hclaim ℝ μ 2 (by omega) E hEcard hEmeas W hWmeas hWdisj hWpos
      (1 / 10) (9 / 10) (by norm_num) (by norm_num) (by norm_num) hnot_sup
  have hZpos : 0 < prodMeas μ Z := by
    rw [hprodW] at hZprod
    norm_num at hZprod
    linarith
  have hle1 : edgeDensity μ E Z ≤ 1 := edgeDensity_le_one μ E Z hZpos
  rw [hdensW] at hZdens
  norm_num at hZdens
  linarith

/-! Shared definitions -/

def InGeneralPosition {d : ℕ} (P : Finset (Fin d → ℝ)) : Prop :=
  ∀ S ⊆ P, S.card ≤ d + 1 → AffineIndependent ℝ (fun p : S => (p : Fin d → ℝ))

def hypDeg {V : Type*} [DecidableEq V] (E : Finset (Finset V)) (v : V) : ℕ :=
  (E.filter (fun e => v ∈ e)).card

noncomputable def maxStabbed {V : Type*} {d : ℕ} (E : Finset (Finset V))
    (f : V → (Fin d → ℝ)) : ℕ :=
  sSup {m : ℕ | ∃ p : Fin d → ℝ,
    (E.filter (fun e : Finset V => p ∈ convexHull ℝ (f '' (e : Set V)))).card = m}

noncomputable def overlapNumber {V : Type*} (d : ℕ) (E : Finset (Finset V)) : ℝ :=
  sInf {r : ℝ | ∃ f : V → (Fin d → ℝ), Function.Injective f ∧
    r = (maxStabbed E f : ℝ) / (E.card : ℝ)}

noncomputable def completeHypergraph (d n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard (d + 1)

noncomputable def cComplete (d n : ℕ) : ℝ :=
  overlapNumber d (completeHypergraph d n)

noncomputable def cDim (d : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n => cComplete d n)

def IsHomogeneousSub {d k : ℕ} (q : Fin d → ℝ) (A : Fin k → Set (Fin d → ℝ))
    (I : Finset (Fin k)) : Prop :=
  (∀ v : I → (Fin d → ℝ), (∀ i : I, v i ∈ A i.1) →
    q ∈ convexHull ℝ (Set.range v)) ∨
  (∀ v : I → (Fin d → ℝ), (∀ i : I, v i ∈ A i.1) →
    q ∉ convexHull ℝ (Set.range v))

def IsHomogeneousPt {d : ℕ} (q : Fin d → ℝ)
    (S : Fin (d + 1) → Set (Fin d → ℝ)) : Prop :=
  (∀ v : Fin (d + 1) → (Fin d → ℝ), (∀ i, v i ∈ S i) →
    q ∈ convexHull ℝ (Set.range v)) ∨
  (∀ v : Fin (d + 1) → (Fin d → ℝ), (∀ i, v i ∈ S i) →
    q ∉ convexHull ℝ (Set.range v))

def ray2 (q σ : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ x = q + t • σ}

def IsExposed (P : Finset (Fin 2 → ℝ)) (q σ : Fin 2 → ℝ) : Prop :=
  (((P.powersetCard 2).filter
    (fun e : Finset (Fin 2 → ℝ) =>
      (ray2 q σ ∩ convexHull ℝ (e : Set (Fin 2 → ℝ))).Nonempty)).card : ℝ) <
    ((P.card : ℝ) ^ 2) / 9

def Disk2 (R : ℝ) : Type :=
  {q : Fin 2 → ℝ // q 0 ^ 2 + q 1 ^ 2 ≤ R ^ 2}

def Circle2 (R : ℝ) : Type :=
  {ρ : Fin 2 → ℝ // ρ 0 ^ 2 + ρ 1 ^ 2 = R ^ 2}

instance (R : ℝ) : TopologicalSpace (Disk2 R) := inferInstanceAs (TopologicalSpace (Subtype _))
instance (R : ℝ) : TopologicalSpace (Circle2 R) := inferInstanceAs (TopologicalSpace (Subtype _))

noncomputable def polarAngle (v : Fin 2 → ℝ) : ℝ :=
  let a := Complex.arg ⟨v 0, v 1⟩
  if 0 ≤ a then a else a + 2 * Real.pi

def closedSector (q σ τ : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {p | p = q ∨
    let α := polarAngle σ
    let β := polarAngle τ
    let θ := polarAngle (p - q)
    if α ≤ β then α ≤ θ ∧ θ ≤ β else α ≤ θ ∨ θ ≤ β}

def setI (P : Finset (Fin 2 → ℝ)) (R : ℝ) : Set (Disk2 R × Circle2 R) :=
  {x | IsExposed P x.1.1 x.2.1 ∨
    ∃ σ τ : Circle2 R, IsExposed P x.1.1 σ.1 ∧ IsExposed P x.1.1 τ.1 ∧
      ((P.filter (fun p => p ∈ closedSector x.1.1 σ.1 τ.1)).card : ℝ) < (P.card : ℝ) / 3 ∧
      ray2 x.1.1 x.2.1 ⊆ closedSector x.1.1 σ.1 τ.1}

def IsProperSubinterval (R : ℝ) (A : Set (Circle2 R)) : Prop :=
  A.Nonempty ∧ A ≠ Set.univ ∧
  ∃ J : Set ℝ, Set.OrdConnected J ∧
    (∀ θ₁ ∈ J, ∀ θ₂ ∈ J, |θ₁ - θ₂| < 2 * Real.pi) ∧
    A = {ρ : Circle2 R | ∃ θ ∈ J, ρ.1 0 = R * Real.cos θ ∧ ρ.1 1 = R * Real.sin θ}

def IsProperClosedSubinterval (R : ℝ) (A : Set (Circle2 R)) : Prop :=
  ∃ α β : ℝ, α ≤ β ∧ β - α < 2 * Real.pi ∧
    A = {ρ : Circle2 R | ∃ θ ∈ Set.Icc α β, ρ.1 0 = R * Real.cos θ ∧ ρ.1 1 = R * Real.sin θ}

def HyperplaneNull {d : ℕ} (μ : Measure (Fin d → ℝ)) : Prop :=
  ∀ (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 → μ {x | f x = c} = 0

/-! Refutable claims in Module 1 -/

/-- Lemma 9.3 (faithful to printed text, covering all of R^d). -/
def claim_2 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n →
    ∀ (P : Finset (Fin d → ℝ)), P.card = n →
      ∃ (k : ℕ) (R : Fin k → Set (Fin d → ℝ)),
        k ≤ n ^ (d ^ 2) ∧
        (∀ x : Fin d → ℝ, ∃ i : Fin k, x ∈ R i) ∧
        (∀ (i : Fin k) (x y : Fin d → ℝ), x ∈ R i → y ∈ R i →
          ∀ S ∈ P.powersetCard (d + 1),
            x ∈ convexHull ℝ (S : Set (Fin d → ℝ)) ↔
            y ∈ convexHull ℝ (S : Set (Fin d → ℝ)))

/-- Proposition 2.1 (as printed). -/
def claim_12 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (P : Finset (Fin 2 → ℝ)), P.card = n →
      ∃ q : Fin 2 → ℝ, ∀ σ : Fin 2 → ℝ, σ ≠ 0 → ¬ IsExposed P q σ

/-- Claim 2.2 (as printed). -/
def claim_13 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (P : Finset (Fin 2 → ℝ)), P.card = n →
      (∀ q : Fin 2 → ℝ, ∃ σ : Fin 2 → ℝ, σ ≠ 0 ∧ IsExposed P q σ) →
      ∀ (R : ℝ), 0 < R → (∀ p ∈ P, p 0 ^ 2 + p 1 ^ 2 < R ^ 2) →
        IsOpen (setI P R) ∧
        (∀ ρ : Circle2 R, (⟨ρ.1, le_of_eq ρ.2⟩, ρ) ∈ setI P R) ∧
        (∀ q : Disk2 R, IsProperSubinterval R {ρ : Circle2 R | (q, ρ) ∈ setI P R})

/-- Lemma 7.2 (as printed). -/
def claim_23 : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
    ∀ (v : Fin (d + 1) → (Fin d → ℝ)),
      let V : Finset (Fin d → ℝ) := Finset.univ.image v
      ∀ (q : Fin d → ℝ),
        q ∈ convexHull ℝ (V : Set (Fin d → ℝ)) ↔
        ∀ X : Finset (Fin d → ℝ), X ⊆ V → X.Nonempty → X ≠ V →
          ∃ f : (Fin d → ℝ) →ₗ[ℝ] ℝ,
            (∀ x ∈ X, f x < f q) ∧ (∀ y ∈ V \ X, f q < f y)

/-! Open claims typecheck -/

/-- Theorem 1.2 (Pach). -/
def claim_4 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c' : ℝ, 0 < c' ∧
    ∀ (n : ℕ) (P : Finset (Fin d → ℝ)), P.card = n →
      ∃ (Q : Fin (d + 1) → Finset (Fin d → ℝ)) (q : Fin d → ℝ),
        (∀ i, Q i ⊆ P) ∧
        Pairwise (Function.onFun Disjoint Q) ∧
        (∀ i, (Q i).card = Nat.floor (c' * (n : ℝ))) ∧
        ∀ v : Fin (d + 1) → (Fin d → ℝ), (∀ i, v i ∈ Q i) →
          q ∈ convexHull ℝ (Set.range v)

/-- Theorem 1.3 (2/9 sparse triple systems). -/
def claim_5 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 1 ≤ k ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∃ E : Finset (Finset (Fin n)),
        (∀ e ∈ E, e.card = 3) ∧
        (∀ v : Fin n, hypDeg E v = k) ∧
        ∀ f : Fin n → (Fin 2 → ℝ), Function.Injective f →
          ∃ p : Fin 2 → ℝ,
            ((2 : ℝ) / 9 - ε) * (E.card : ℝ) ≤
              ((E.filter (fun e : Finset (Fin n) =>
                p ∈ convexHull ℝ (f '' (e : Set (Fin n))))).card : ℝ)) ∧
  (∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 1 ≤ k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ E : Finset (Finset (Fin n)),
        (∀ e ∈ E, e.card = 3) →
        (∀ v : Fin n, hypDeg E v = k) →
        ∃ f : Fin n → (Fin 2 → ℝ), Function.Injective f ∧
          ∀ p : Fin 2 → ℝ,
            ((E.filter (fun e : Finset (Fin n) =>
              p ∈ convexHull ℝ (f '' (e : Set (Fin n))))).card : ℝ) <
              ((2 : ℝ) / 9 + ε) * (E.card : ℝ))

/-- Theorem 1.4 (higher-dim sparse hypergraphs). -/
def claim_6 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ (c : ℝ) (k : ℕ), 0 < c ∧ 1 ≤ k ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∃ E : Finset (Finset (Fin n)),
        (∀ e ∈ E, e.card = d + 1) ∧
        (∀ v : Fin n, hypDeg E v = k) ∧
        ∀ f : Fin n → (Fin d → ℝ), Function.Injective f →
          ∃ p : Fin d → ℝ,
            c * (E.card : ℝ) ≤
              ((E.filter (fun e : Finset (Fin n) =>
                p ∈ convexHull ℝ (f '' (e : Set (Fin n))))).card : ℝ)

/-- Theorem 1.5 (PGL_r(F_{p^m}) Cayley clique hypergraph). -/
noncomputable def pglCliqueEdges (p m r : ℕ) [Fact p.Prime]
    (S : Finset (Matrix.ProjGenLinGroup (Fin r) (GaloisField p m))) :
    Finset (Finset (Matrix.ProjGenLinGroup (Fin r) (GaloisField p m))) :=
  haveI : Finite (Matrix.ProjGenLinGroup (Fin r) (GaloisField p m)) :=
    Finite.of_surjective Matrix.ProjGenLinGroup.mk Matrix.ProjGenLinGroup.mk_surjective
  letI : Fintype (Matrix.ProjGenLinGroup (Fin r) (GaloisField p m)) := Fintype.ofFinite _
  ((Finset.univ : Finset (Matrix.ProjGenLinGroup (Fin r) (GaloisField p m))).powersetCard r).filter
    (fun e => ∀ g₁ ∈ e, ∀ g₂ ∈ e, g₁ ≠ g₂ → g₁ * g₂⁻¹ ∈ S)

def claim_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ (r : ℕ), 3 ≤ r →
    ∃ (k : ℕ) (c : ℝ), 0 < c ∧
      (∀ (m : ℕ), 1 ≤ m →
        ∃ S : Finset (Matrix.ProjGenLinGroup (Fin r) (GaloisField p m)),
          (∀ s ∈ S, s⁻¹ ∈ S) ∧
          Subgroup.closure (S : Set (Matrix.ProjGenLinGroup (Fin r) (GaloisField p m))) = ⊤ ∧
          S.card ≤ k) ∧
      (∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ 1 ≤ m ∧
        ∃ S : Finset (Matrix.ProjGenLinGroup (Fin r) (GaloisField p m)),
          (∀ s ∈ S, s⁻¹ ∈ S) ∧
          Subgroup.closure (S : Set (Matrix.ProjGenLinGroup (Fin r) (GaloisField p m))) = ⊤ ∧
          S.card ≤ k ∧
          (pglCliqueEdges p m r S).Nonempty ∧ c ≤ overlapNumber (r - 1) (pglCliqueEdges p m r S))

/-- Theorem 1.7 (regular hypergraphs reaching c(d) - eps). -/
def claim_9 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ ε : ℝ, 0 < ε →
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (d + 1) ∣ n →
        ∃ E : Finset (Finset (Fin n)),
          (∀ e ∈ E, e.card = d + 1) ∧
          (∀ v : Fin n, hypDeg E v = r) ∧
          cDim d - ε ≤ overlapNumber d E

/-- Corollary 1.9 (discrete geometric equipartition). -/
def claim_11 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ ε : ℝ, 0 < ε →
    ∃ K : ℕ, d + 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      ∀ (P : Finset (Fin d → ℝ)) (q : Fin d → ℝ),
        ∃ Q : Fin k → Finset (Fin d → ℝ),
          Pairwise (Function.onFun Disjoint Q) ∧
          Finset.univ.biUnion Q = P ∧
          (∀ i j : Fin k, (Q i).card ≤ (Q j).card + 1) ∧
          ((((Finset.univ : Finset (Fin k)).powersetCard (d + 1)).filter
            (fun I => ¬ IsHomogeneousSub q (fun i => (Q i : Set (Fin d → ℝ))) I)).card : ℝ) ≤
            ε * (k.choose (d + 1) : ℝ)

/-- Lemma 2.3 (set-valued Brouwer fixed point). -/
def claim_14 : Prop :=
  ∀ (R : ℝ), 0 < R →
    ∀ (J : Set (Disk2 R × Circle2 R)),
      IsClosed J →
      (∀ q : Disk2 R, IsProperClosedSubinterval R {ρ : Circle2 R | (q, ρ) ∈ J}) →
      ∃ ρ : Circle2 R, (⟨ρ.1, le_of_eq ρ.2⟩, ρ) ∈ J

/-- Lemma 3.1 (random equipartitions). -/
def claim_15 : Prop :=
  ∀ (δ : ℝ), 0 < δ →
    let b : ℕ := Nat.ceil (δ⁻¹ ^ 3)
    let β : ℝ := 2 * Real.exp (-2 * δ ^ 2 * (b : ℝ))
    let r : ℕ := Nat.ceil (4 * β⁻¹ ^ 2 * (b : ℝ))
    let t : ℕ := Nat.ceil ((r : ℝ) * δ⁻¹)
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → b ∣ n →
      ∃ P : Fin t → Finset (Finset (Fin n)),
        (∀ i : Fin t,
          (P i : Set (Finset (Fin n))).PairwiseDisjoint id ∧
          (P i).biUnion id = Finset.univ ∧
          ∀ A ∈ P i, A.card = b) ∧
        (∀ i j : Fin t, i ≠ j → ∀ A ∈ P i, ∀ B ∈ P j, (A ∩ B).card ≤ 2) ∧
        (∀ S : Finset (Fin n),
          ((Finset.univ : Finset (Fin t)).filter (fun i =>
            β * ((n : ℝ) / (b : ℝ)) ≤
              (((P i).filter (fun A =>
                ((S.card : ℝ) / (n : ℝ) + δ) * (b : ℝ) ≤ ((A ∩ S).card : ℝ))).card : ℝ))).card < r)

/-- Lemma 7.3 (ham sandwich through q). -/
def claim_24 : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
    ∀ (μ : Measure (Fin d → ℝ)), IsFiniteMeasure μ → HyperplaneNull μ →
      ∀ (S : Fin (d - 1) → Set (Fin d → ℝ)), (∀ i, MeasurableSet (S i)) →
        ∀ (q : Fin d → ℝ),
          ∃ f : (Fin d → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧
            ∀ i : Fin (d - 1),
              μ (S i ∩ {x | f x < f q}) = μ (S i ∩ {x | f q < f x})

/-! Refutations -/

lemma mem_convexHull_pair_dim1 {a b x : Fin 1 → ℝ} (hab : a 0 ≤ b 0) :
    x ∈ convexHull ℝ ({a, b} : Set (Fin 1 → ℝ)) ↔ a 0 ≤ x 0 ∧ x 0 ≤ b 0 := by
  rw [convexHull_pair, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, htx⟩
    have h0 : (1 - t) * a 0 + t * b 0 = x 0 := by
      have := congrFun htx 0
      simpa using this
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hab with heq | hlt
    · refine ⟨0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
      ext i; fin_cases i
      have : x 0 = a 0 := le_antisymm (hxb.trans heq.symm.le) hax
      simp [this]
    · refine ⟨(x 0 - a 0) / (b 0 - a 0), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      ext i; fin_cases i
      have hne : b 0 - a 0 ≠ 0 := by linarith
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_zero]
      field_simp; ring

theorem refute_claim_2 : ¬ claim_2 := by
  intro hclaim
  let p0 : Fin 1 → ℝ := fun _ => 0
  let p1 : Fin 1 → ℝ := fun _ => 1
  let p2 : Fin 1 → ℝ := fun _ => 2
  have h01 : p0 ≠ p1 := fun h => by have := congrFun h 0; norm_num [p0, p1] at this
  have h02 : p0 ≠ p2 := fun h => by have := congrFun h 0; norm_num [p0, p2] at this
  have h12 : p1 ≠ p2 := fun h => by have := congrFun h 0; norm_num [p1, p2] at this
  let P : Finset (Fin 1 → ℝ) := {p0, p1, p2}
  have hPcard : P.card = 3 := by
    simp [P, h01, h02, h12]
  obtain ⟨k, R, hk, hcov, hsame⟩ := hclaim 1 3 (by omega) (by omega) P hPcard
  have hk3 : k ≤ 3 := by simpa using hk
  let pts : Fin 4 → (Fin 1 → ℝ) := fun j =>
    match j with
    | ⟨0, _⟩ => fun _ => -1
    | ⟨1, _⟩ => fun _ => 1 / 2
    | ⟨2, _⟩ => fun _ => 1
    | ⟨3, _⟩ => fun _ => 3 / 2
  have hchoose : ∀ j : Fin 4, ∃ i : Fin k, pts j ∈ R i := fun j => hcov (pts j)
  choose idx hidx using hchoose
  have hinj : Function.Injective idx := by
    intro a b hab
    by_contra hne
    have hS01 : ({p0, p1} : Finset (Fin 1 → ℝ)) ∈ P.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      refine ⟨by intro x hx; simp [P] at hx ⊢; tauto, Finset.card_pair h01⟩
    have hS12 : ({p1, p2} : Finset (Fin 1 → ℝ)) ∈ P.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      refine ⟨by intro x hx; simp [P] at hx ⊢; tauto, Finset.card_pair h12⟩
    have hS02 : ({p0, p2} : Finset (Fin 1 → ℝ)) ∈ P.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      refine ⟨by intro x hx; simp [P] at hx ⊢; tauto, Finset.card_pair h02⟩
    have heq01 := hsame (idx a) (pts a) (pts b) (hidx a) (hab ▸ hidx b) {p0, p1} hS01
    have heq12 := hsame (idx a) (pts a) (pts b) (hidx a) (hab ▸ hidx b) {p1, p2} hS12
    have heq02 := hsame (idx a) (pts a) (pts b) (hidx a) (hab ▸ hidx b) {p0, p2} hS02
    simp only [Finset.coe_insert, Finset.coe_singleton] at heq01 heq12 heq02
    rw [mem_convexHull_pair_dim1 (by norm_num [p0, p1]),
        mem_convexHull_pair_dim1 (by norm_num [p0, p1])] at heq01
    rw [mem_convexHull_pair_dim1 (by norm_num [p1, p2]),
        mem_convexHull_pair_dim1 (by norm_num [p1, p2])] at heq12
    rw [mem_convexHull_pair_dim1 (by norm_num [p0, p2]),
        mem_convexHull_pair_dim1 (by norm_num [p0, p2])] at heq02
    fin_cases a <;> fin_cases b <;>
      first
      | exact hne rfl
      | (norm_num [pts, p0, p1, p2] at heq01; done)
      | (norm_num [pts, p0, p1, p2] at heq12; done)
      | (norm_num [pts, p0, p1, p2] at heq02; done)
  have hle : 4 ≤ k := by
    have := Fintype.card_le_of_injective idx hinj
    simpa using this
  omega

theorem refute_claim_12 : ¬ claim_12 := by
  intro hclaim
  let P : Finset (Fin 2 → ℝ) := {0}
  obtain ⟨q, hq⟩ := hclaim 1 (le_refl 1) P (Finset.card_singleton 0)
  have hσ : (fun _ : Fin 2 => (1 : ℝ)) ≠ 0 := by
    intro h; have := congrFun h 0; norm_num at this
  apply hq (fun _ => 1) hσ
  unfold IsExposed
  have hpow : P.powersetCard 2 = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simp [P]
  simp [hpow, P]

theorem refute_claim_13 : ¬ claim_13 := by
  intro hclaim
  let P : Finset (Fin 2 → ℝ) := {0}
  have hall_exp : ∀ q : Fin 2 → ℝ, ∀ σ : Fin 2 → ℝ, IsExposed P q σ := by
    intro q σ
    unfold IsExposed
    have hpow : P.powersetCard 2 = ∅ := by
      rw [Finset.powersetCard_eq_empty]
      simp [P]
    simp [hpow, P]
  have hcontra : ∀ q : Fin 2 → ℝ, ∃ σ : Fin 2 → ℝ, σ ≠ 0 ∧ IsExposed P q σ := by
    intro q
    exact ⟨fun _ => 1, fun h => by have := congrFun h 0; norm_num at this, hall_exp q _⟩
  have hR : ∀ p ∈ P, p 0 ^ 2 + p 1 ^ 2 < (1 : ℝ) ^ 2 := by
    intro p hp
    simp [P] at hp
    subst hp
    norm_num
  obtain ⟨_, _, hprop⟩ := hclaim 1 (le_refl 1) P (Finset.card_singleton 0) hcontra 1 (by norm_num) hR
  let q0 : Disk2 1 := ⟨0, by norm_num⟩
  have hne_univ := (hprop q0).2.1
  apply hne_univ
  ext ρ
  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact Or.inl (hall_exp q0.1 ρ.1)

theorem refute_claim_23 : ¬ claim_23 := by
  intro hclaim
  let v : Fin 2 → (Fin 1 → ℝ) := fun i _ => if i = 0 then 0 else 1
  have hq : v 0 ∈ convexHull ℝ ((Finset.univ.image v : Finset (Fin 1 → ℝ)) : Set (Fin 1 → ℝ)) := by
    apply subset_convexHull ℝ
    simp
  have hsep := (hclaim 1 (le_refl 1) v (v 0)).mp hq
  let X : Finset (Fin 1 → ℝ) := {v 0}
  have hXV : X ⊆ Finset.univ.image v := by
    intro x hx
    simp [X] at hx
    subst hx
    exact Finset.mem_image_of_mem v (Finset.mem_univ 0)
  have hXne : X.Nonempty := Finset.singleton_nonempty (v 0)
  have hXprop : X ≠ Finset.univ.image v := by
    intro heq
    have h1 : v 1 ∈ X := by
      rw [heq]; exact Finset.mem_image_of_mem v (Finset.mem_univ 1)
    simp [X] at h1
    have := congrFun h1 0
    norm_num [v] at this
  obtain ⟨f, hfX, _⟩ := hsep X hXV hXne hXprop
  have hlt := hfX (v 0) (by simp [X])
  exact lt_irrefl _ hlt

noncomputable def hypergraphMeas {V : Type} [MeasurableSpace V] (μ : Measure V)
    (h : ℕ) (E : Set (Finset V)) : ℝ :=
  ((Measure.pi (fun _ : Fin h => μ))
    {v : Fin h → V | Finset.univ.image v ∈ E}).toReal

noncomputable def hypergraphDensity {V : Type} [MeasurableSpace V] (μ : Measure V)
    (h : ℕ) (E : Set (Finset V)) : ℝ :=
  hypergraphMeas μ h E / ((μ Set.univ).toReal ^ h)

def IsHomogeneousHyp {V : Type} {h : ℕ} (E : Set (Finset V)) (W : Fin h → Set V) : Prop :=
  Pairwise (Function.onFun Disjoint W) ∧
  ((∀ v : Fin h → V, (∀ i, v i ∈ W i) → Finset.univ.image v ∈ E) ∨
   (∀ v : Fin h → V, (∀ i, v i ∈ W i) → Finset.univ.image v ∉ E))

def IsHomogeneousHypSub {V : Type} {k : ℕ} (E : Set (Finset V)) (P : Fin k → Set V)
    (I : Finset (Fin k)) : Prop :=
  (∀ v : I → V, (∀ i : I, v i ∈ P i.1) → Finset.univ.image v ∈ E) ∨
  (∀ v : I → V, (∀ i : I, v i ∈ P i.1) → Finset.univ.image v ∉ E)

def IsStructured {V : Type} [MeasurableSpace V] (μ : Measure V)
    (h : ℕ) (E : Set (Finset V)) (c : ℝ) : Prop :=
  ∀ S : Fin h → Set V,
    (∀ i, MeasurableSet (S i)) →
    Pairwise (Function.onFun Disjoint S) →
    ∃ Y : Fin h → Set V,
      (∀ i, MeasurableSet (Y i)) ∧
      (∀ i, Y i ⊆ S i) ∧
      (∀ i, c * (μ (S i)).toReal ≤ (μ (Y i)).toReal) ∧
      IsHomogeneousHyp E Y

def completePartiteEdges {V : Type} {h : ℕ} (A : Fin h → Set V) : Set (Finset V) :=
  {e : Finset V | ∃ v : Fin h → V, (∀ i, v i ∈ A i) ∧ Finset.univ.image v = e}

def unionPartiteEdges {V : Type} {m h : ℕ} (C : Fin m → Fin h → Set V) : Set (Finset V) :=
  ⋃ t : Fin m, completePartiteEdges (C t)

def homHypergraph {V : Type} {m : ℕ} (h : ℕ) (E : Set (Finset V))
    (P : Fin m → Set V) : Set (Finset V) :=
  {e : Finset V | ∃ idx : Fin h → Fin m,
    IsHomogeneousHyp E (fun r => P (idx r)) ∧
    ∃ v : Fin h → V, (∀ r, v r ∈ P (idx r)) ∧ Finset.univ.image v = e}

/-! Section 6 claims -/

/-- Theorem 6.1. -/
def claim_17 : Prop :=
  ∀ (c ε : ℝ), 0 < c → 0 < ε → ∀ (h : ℕ), 1 ≤ h →
    ∃ K : ℕ, h ≤ K ∧
      ∀ (V : Type) [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ] [NoAtoms μ],
        ∀ (E : Set (Finset V)),
          (∀ e ∈ E, e.card = h) →
          IsStructured μ h E c →
          ∀ (k : ℕ), K ≤ k →
            ∃ P : Fin k → Set V,
              (∀ i, MeasurableSet (P i)) ∧
              Pairwise (Function.onFun Disjoint P) ∧
              (⋃ i, P i) = Set.univ ∧
              (∀ i, (μ (P i)).toReal = (μ Set.univ).toReal / (k : ℝ)) ∧
              ((((Finset.univ : Finset (Fin k)).powersetCard h).filter
                (fun I => ¬ IsHomogeneousHypSub E P I)).card : ℝ) ≤
                ε * (k.choose h : ℝ)

/-- Lemma 6.2. -/
def claim_18 : Prop :=
  ∀ (V : Type) [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ] [NoAtoms μ]
    (h : ℕ), 1 ≤ h →
    0 < (μ Set.univ).toReal →
    ∀ (E : Set (Finset V)),
      (∀ e ∈ E, e.card = h) →
      MeasurableSet {v : Fin h → V | Finset.univ.image v ∈ E} →
      ∃ P : Fin h → Set V,
        (∀ i, MeasurableSet (P i)) ∧
        Pairwise (Function.onFun Disjoint P) ∧
        (⋃ i, P i) = Set.univ ∧
        (∀ i, (μ (P i)).toReal = (μ Set.univ).toReal / (h : ℝ)) ∧
        edgeDensity μ E P ≥ hypergraphDensity μ h E / 2

/-- Lemma 6.4. -/
def claim_19 : Prop :=
  ∀ (γ δ : ℝ), 0 < γ → 0 < δ → ∀ (h : ℕ), 1 ≤ h →
    ∃ α : ℝ, 0 < α ∧
      ∀ (V : Type) [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ] [NoAtoms μ],
        0 < (μ Set.univ).toReal →
        ∀ (E : Set (Finset V)),
          (∀ e ∈ E, e.card = h) →
          MeasurableSet {v : Fin h → V | Finset.univ.image v ∈ E} →
          hypergraphDensity μ h E ≥ 8 * δ →
          ∃ X : Fin h → Set V,
            (∀ i, MeasurableSet (X i)) ∧
            Pairwise (Function.onFun Disjoint X) ∧
            IsSuperregular μ E X γ δ ∧
            prodMeas μ X ≥ α * (μ Set.univ).toReal ^ h

/-- Lemma 6.5. -/
def claim_20 : Prop :=
  ∀ (c ε : ℝ), 0 < c → 0 < ε → ∀ (h : ℕ), 1 ≤ h →
    ∃ L : ℕ,
      ∀ (V : Type) [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ] [NoAtoms μ],
        0 < (μ Set.univ).toReal →
        ∀ (E : Set (Finset V)),
          (∀ e ∈ E, e.card = h) →
          IsStructured μ h E c →
          ∃ (m : ℕ) (C : Fin m → Fin h → Set V),
            m ≤ L ∧
            (∀ t i, MeasurableSet (C t i)) ∧
            (∀ t, IsHomogeneousHyp E (C t)) ∧
            hypergraphDensity μ h (unionPartiteEdges C) ≥ 1 - ε

/-- Corollary 6.6. -/
def claim_21 : Prop :=
  ∀ (c ε : ℝ), 0 < c → 0 < ε → ∀ (h : ℕ), 1 ≤ h →
    ∃ M : ℕ,
      ∀ (V : Type) [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ] [NoAtoms μ],
        0 < (μ Set.univ).toReal →
        ∀ (E : Set (Finset V)),
          (∀ e ∈ E, e.card = h) →
          IsStructured μ h E c →
          ∃ (m : ℕ) (P : Fin m → Set V),
            m ≤ M ∧
            (∀ i, MeasurableSet (P i)) ∧
            Pairwise (Function.onFun Disjoint P) ∧
            (⋃ i, P i) = Set.univ ∧
            hypergraphDensity μ h (homHypergraph h E P) ≥ 1 - ε

/-! Part A: Sierpinski theorem for finite non-atomic measures -/

lemma toReal_measure_diff {V : Type} [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ]
    {A B : Set V} (hBA : B ⊆ A) (hB : MeasurableSet B) :
    (μ (A \ B)).toReal = (μ A).toReal - (μ B).toReal := by
  rw [measure_diff hBA hB.nullMeasurableSet (measure_ne_top μ B),
    ENNReal.toReal_sub_of_le (measure_mono hBA) (measure_ne_top μ A)]

lemma exists_measurable_subset_half {V : Type} [MeasurableSpace V] (μ : Measure V)
    [IsFiniteMeasure μ] [NoAtoms μ] {A : Set V} (hA : MeasurableSet A)
    (hpos : 0 < (μ A).toReal) :
    ∃ B ⊆ A, MeasurableSet B ∧ 0 < (μ B).toReal ∧ (μ B).toReal ≤ (μ A).toReal / 2 := by
  have hμpos : 0 < μ A := by
    by_contra h
    have h0 : μ A = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
    rw [h0, ENNReal.toReal_zero] at hpos
    linarith
  obtain ⟨t, htA, ht, ht0, htA'⟩ := NoAtoms.exists_measurable_subset_lt hA hμpos
  have ht_pos : 0 < (μ t).toReal := ENNReal.toReal_pos ht0.ne' (measure_ne_top μ t)
  have ht_lt : (μ t).toReal < (μ A).toReal :=
    (ENNReal.toReal_lt_toReal (measure_ne_top μ t) (measure_ne_top μ A)).mpr htA'
  have hdiff : (μ (A \ t)).toReal = (μ A).toReal - (μ t).toReal := toReal_measure_diff μ htA ht
  by_cases hle : (μ t).toReal ≤ (μ A).toReal / 2
  · exact ⟨t, htA, ht, ht_pos, hle⟩
  · exact ⟨A \ t, Set.diff_subset, hA.diff ht, by linarith, by linarith⟩

lemma exists_measurable_subset_pos_le {V : Type} [MeasurableSpace V] (μ : Measure V)
    [IsFiniteMeasure μ] [NoAtoms μ] {A : Set V} (hA : MeasurableSet A)
    (hpos : 0 < (μ A).toReal) {ε : ℝ} (hε : 0 < ε) :
    ∃ B ⊆ A, MeasurableSet B ∧ 0 < (μ B).toReal ∧ (μ B).toReal ≤ ε := by
  have hiter : ∀ n : ℕ, ∃ B ⊆ A, MeasurableSet B ∧ 0 < (μ B).toReal ∧
      (μ B).toReal ≤ (μ A).toReal / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => exact ⟨A, Set.Subset.rfl, hA, hpos, by simp⟩
    | succ n ih =>
      obtain ⟨B, hBA, hB, hBpos, hBle⟩ := ih
      obtain ⟨C, hCB, hC, hCpos, hCle⟩ := exists_measurable_subset_half μ hB hBpos
      refine ⟨C, hCB.trans hBA, hC, hCpos, ?_⟩
      calc (μ C).toReal ≤ (μ B).toReal / 2 := hCle
        _ ≤ ((μ A).toReal / (2 : ℝ) ^ n) / 2 := by linarith
        _ = (μ A).toReal / (2 : ℝ) ^ (n + 1) := by rw [pow_succ, div_div]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hpos) (by norm_num : (1 : ℝ) / 2 < 1)
  obtain ⟨B, hBA, hB, hBpos, hBle⟩ := hiter n
  refine ⟨B, hBA, hB, hBpos, le_trans hBle ?_⟩
  rw [one_div_pow] at hn
  rw [div_eq_mul_inv]
  have h1 : (μ A).toReal * ((2 : ℝ) ^ n)⁻¹ < ε := by
    have := (lt_div_iff₀ hpos).mp hn
    rw [one_div, mul_comm] at this
    exact this
  exact le_of_lt h1

lemma exists_measurable_subset_measure_eq {V : Type} [MeasurableSpace V] (μ : Measure V)
    [IsFiniteMeasure μ] [NoAtoms μ] {A : Set V} (hA : MeasurableSet A)
    {b : ℝ} (hb0 : 0 ≤ b) (hbA : b ≤ (μ A).toReal) :
    ∃ B ⊆ A, MeasurableSet B ∧ (μ B).toReal = b := by
  by_cases h0 : b = 0
  · exact ⟨∅, Set.empty_subset A, MeasurableSet.empty, by simp [h0]⟩
  by_cases h1 : b = (μ A).toReal
  · exact ⟨A, Set.Subset.rfl, hA, h1.symm⟩
  have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm h0)
  have hblt : b < (μ A).toReal := lt_of_le_of_ne hbA h1
  let valid (B : Set V) : Set ℝ :=
    {x : ℝ | ∃ C ⊆ A \ B, MeasurableSet C ∧ (μ B).toReal + (μ C).toReal ≤ b ∧ (μ C).toReal = x}
  have hvalid_ne : ∀ B : Set V, (μ B).toReal ≤ b → (valid B).Nonempty := fun B hB =>
    ⟨0, ∅, Set.empty_subset _, MeasurableSet.empty, by simpa using hB, by simp⟩
  have hvalid_bdd : ∀ B : Set V, BddAbove (valid B) := fun B =>
    ⟨b, by
      rintro x ⟨C, _, _, hle, rfl⟩
      linarith [ENNReal.toReal_nonneg (a := μ B)]⟩
  have hstep : ∀ B : Set V, B ⊆ A → MeasurableSet B → (μ B).toReal ≤ b →
      ∃ C ⊆ A \ B, MeasurableSet C ∧ (μ B).toReal + (μ C).toReal ≤ b ∧
        sSup (valid B) / 2 ≤ (μ C).toReal := by
    intro B _ _ hBle
    set r := sSup (valid B)
    have hr0 : 0 ≤ r := le_csSup (hvalid_bdd B)
      ⟨∅, Set.empty_subset _, MeasurableSet.empty, by simpa using hBle, by simp⟩
    rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
    · exact ⟨∅, Set.empty_subset _, MeasurableSet.empty, by simpa using hBle, by simp [← hr_eq]⟩
    · have hlt : r / 2 < r := by linarith
      obtain ⟨x, hx, hrx⟩ := exists_lt_of_lt_csSup (hvalid_ne B hBle) hlt
      obtain ⟨C, hCA, hC, hle, rfl⟩ := hx
      exact ⟨C, hCA, hC, hle, le_of_lt hrx⟩
  let next : {p : Set V // p ⊆ A ∧ MeasurableSet p ∧ (μ p).toReal ≤ b} →
      {p : Set V // p ⊆ A ∧ MeasurableSet p ∧ (μ p).toReal ≤ b} := fun p =>
    let C := Classical.choose (hstep p.1 p.2.1 p.2.2.1 p.2.2.2)
    have hC := Classical.choose_spec (hstep p.1 p.2.1 p.2.2.1 p.2.2.2)
    ⟨p.1 ∪ C,
      Set.union_subset p.2.1 (hC.1.trans Set.diff_subset),
      p.2.2.1.union hC.2.1,
      by
        have hdisj : Disjoint p.1 C := Set.disjoint_of_subset_right hC.1 disjoint_sdiff_self_right
        rw [measure_union hdisj hC.2.1, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
        exact hC.2.2.1⟩
  let seq : ℕ → {p : Set V // p ⊆ A ∧ MeasurableSet p ∧ (μ p).toReal ≤ b} :=
    fun n => Nat.rec ⟨∅, Set.empty_subset A, MeasurableSet.empty, by simp [hb0]⟩ (fun _ prev => next prev) n
  have hmono : Monotone (fun n => (seq n).1) := by
    refine monotone_nat_of_le_succ fun n => ?_
    exact Set.subset_union_left
  let U : Set V := ⋃ n : ℕ, (seq n).1
  have hUA : U ⊆ A := Set.iUnion_subset fun n => (seq n).2.1
  have hUmeas : MeasurableSet U := MeasurableSet.iUnion fun n => (seq n).2.2.1
  have hUle : (μ U).toReal ≤ b := by
    have hlim : Filter.Tendsto (fun n => μ (seq n).1) Filter.atTop (nhds (μ U)) :=
      MeasureTheory.tendsto_measure_iUnion_atTop hmono
    have hlimR : Filter.Tendsto (fun n => (μ (seq n).1).toReal) Filter.atTop (nhds (μ U).toReal) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ U)).comp hlim
    exact le_of_tendsto hlimR (Filter.Eventually.of_forall fun n => (seq n).2.2.2)
  refine ⟨U, hUA, hUmeas, le_antisymm hUle ?_⟩
  by_contra hlt
  push_neg at hlt
  set ε := b - (μ U).toReal
  have hε : 0 < ε := by linarith
  have hAU_pos : 0 < (μ (A \ U)).toReal := by
    rw [toReal_measure_diff μ hUA hUmeas]; linarith
  obtain ⟨D, hDAU, hDmeas, hDpos, hDle⟩ := exists_measurable_subset_pos_le μ (hA.diff hUmeas) hAU_pos hε
  have hgrow : ∀ n : ℕ, (μ (seq n).1).toReal + (μ D).toReal / 2 ≤ (μ (seq (n + 1)).1).toReal := by
    intro n
    have hsub : D ⊆ A \ (seq n).1 := by
      intro x hx
      have hx' := hDAU hx
      exact ⟨hx'.1, fun hxn => hx'.2 (Set.mem_iUnion.mpr ⟨n, hxn⟩)⟩
    have hseq_le_U : (μ (seq n).1).toReal ≤ (μ U).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ U) (measure_mono (Set.subset_iUnion (fun k => (seq k).1) n))
    have hD_valid : (μ D).toReal ∈ valid (seq n).1 :=
      ⟨D, hsub, hDmeas, by linarith, rfl⟩
    have hD_le_sup : (μ D).toReal ≤ sSup (valid (seq n).1) :=
      le_csSup (hvalid_bdd (seq n).1) hD_valid
    have hCspec := Classical.choose_spec (hstep (seq n).1 (seq n).2.1 (seq n).2.2.1 (seq n).2.2.2)
    set C := Classical.choose (hstep (seq n).1 (seq n).2.1 (seq n).2.2.1 (seq n).2.2.2)
    have hdisj : Disjoint (seq n).1 C := Set.disjoint_of_subset_right hCspec.1 disjoint_sdiff_self_right
    have heq : (seq (n + 1)).1 = (seq n).1 ∪ C := rfl
    rw [heq, measure_union hdisj hCspec.2.1, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    linarith [hCspec.2.2.2]
  have hlin : ∀ n : ℕ, (n : ℝ) * ((μ D).toReal / 2) ≤ (μ (seq n).1).toReal := by
    intro n
    induction n with
    | zero => simp [ENNReal.toReal_nonneg]
    | succ n ih =>
      push_cast
      linarith [hgrow n]
  obtain ⟨N, hN⟩ := exists_nat_gt (b / ((μ D).toReal / 2))
  have hN1 := hlin N
  have hN2 := (seq N).2.2.2
  have hN3 : b < (N : ℝ) * ((μ D).toReal / 2) := (div_lt_iff₀ (by linarith)).mp hN
  linarith

lemma exists_partition_measures_pos {V : Type} [MeasurableSpace V] (μ : Measure V)
    [IsFiniteMeasure μ] [NoAtoms μ] :
    ∀ (m : ℕ) (A : Set V), MeasurableSet A →
      ∀ (w : Fin (m + 1) → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i = (μ A).toReal) →
        ∃ U : Fin (m + 1) → Set V,
          (∀ i, MeasurableSet (U i)) ∧
          Pairwise (Function.onFun Disjoint U) ∧
          (⋃ i, U i) = A ∧
          (∀ i, (μ (U i)).toReal = w i) := by
  intro m
  induction m with
  | zero =>
    intro A hA w _ hsum
    refine ⟨fun _ => A, fun _ => hA, ?_, ?_, ?_⟩
    · intro i j hij; exact absurd (Fin.ext (by omega)) hij
    · ext x; simp only [Set.mem_iUnion]; exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨0, hx⟩⟩
    · intro i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      simpa using hsum.symm
  | succ m ih =>
    intro A hA w hw hsum
    have hw0_le : w 0 ≤ (μ A).toReal := by
      rw [← hsum, Fin.sum_univ_succ]
      have hrest : 0 ≤ ∑ i : Fin (m + 1), w i.succ := Finset.sum_nonneg fun i _ => hw i.succ
      linarith
    obtain ⟨B, hBA, hBmeas, hBval⟩ := exists_measurable_subset_measure_eq μ hA (hw 0) hw0_le
    have hrem_sum : ∑ i : Fin (m + 1), w i.succ = (μ (A \ B)).toReal := by
      have h1 := hsum
      rw [Fin.sum_univ_succ] at h1
      rw [toReal_measure_diff μ hBA hBmeas, hBval]
      linarith
    obtain ⟨U', hU'm, hU'd, hU'u, hU'v⟩ := ih (A \ B) (hA.diff hBmeas) (fun i => w i.succ)
      (fun i => hw i.succ) hrem_sum
    refine ⟨Fin.cases B U', ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases hBmeas hU'm i
    · intro i j hij
      dsimp only [Function.onFun]
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' =>
          have hsub : U' j' ⊆ A \ B := hU'u ▸ Set.subset_iUnion U' j'
          exact Set.disjoint_of_subset_right hsub disjoint_sdiff_self_right
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          have hsub : U' i' ⊆ A \ B := hU'u ▸ Set.subset_iUnion U' i'
          exact Set.disjoint_of_subset_left hsub disjoint_sdiff_self_left
        | succ j' =>
          exact hU'd (fun h' => hij (congrArg Fin.succ h'))
    · ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hx⟩
        refine Fin.cases (fun hxB => hBA hxB) (fun i' hx' => ?_) i hx
        exact (hU'u ▸ Set.subset_iUnion U' i' hx').1
      · intro hxA
        by_cases hxB : x ∈ B
        · exact ⟨0, hxB⟩
        · have hx' : x ∈ ⋃ i', U' i' := by rw [hU'u]; exact ⟨hxA, hxB⟩
          obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp hx'
          exact ⟨i'.succ, hi'⟩
    · intro i; refine Fin.cases hBval hU'v i

lemma exists_equipartition_measure {V : Type} [MeasurableSpace V] (μ : Measure V)
    [IsFiniteMeasure μ] [NoAtoms μ] {A : Set V} (hA : MeasurableSet A)
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ U : Fin t → Set V,
      (∀ i, MeasurableSet (U i)) ∧
      Pairwise (Function.onFun Disjoint U) ∧
      (⋃ i, U i) = A ∧
      (∀ i, (μ (U i)).toReal = (μ A).toReal / (t : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  refine exists_partition_measures_pos μ m A hA (fun _ => (μ A).toReal / ((m + 1 : ℕ) : ℝ))
    (fun _ => div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  field_simp

/-! Part B: Set-level versions of Section 6 density, Lemma 6.2, corrected Lemma 6.3, Lemma 6.4 -/

noncomputable def nuSet {V : Type} [MeasurableSpace V] (μ : Measure V)
    {h : ℕ} (R : Set (Fin h → V)) (W : Fin h → Set V) : ℝ :=
  ((Measure.pi (fun _ : Fin h => μ)) (Set.univ.pi W ∩ R)).toReal

noncomputable def densSet {V : Type} [MeasurableSpace V] (μ : Measure V)
    {h : ℕ} (R : Set (Fin h → V)) (W : Fin h → Set V) : ℝ :=
  nuSet μ R W / prodMeas μ W

def IsSuperregularSet {V : Type} [MeasurableSpace V] (μ : Measure V)
    {h : ℕ} (R : Set (Fin h → V)) (X : Fin h → Set V) (γ δ : ℝ) : Prop :=
  ∀ Y : Fin h → Set V,
    (∀ i, MeasurableSet (Y i)) →
    (∀ i, Y i ⊆ X i) →
    prodMeas μ Y ≥ γ * prodMeas μ X →
    densSet μ R Y ≥ δ

lemma nuSet_eq_nuMeas {V : Type} [MeasurableSpace V] (μ : Measure V)
    {h : ℕ} (E : Set (Finset V)) (W : Fin h → Set V) :
    nuSet μ {v : Fin h → V | Finset.univ.image v ∈ E} W = nuMeas μ E W := by
  unfold nuSet nuMeas
  congr 2
  ext v
  simp [Set.mem_pi]

lemma densSet_eq_edgeDensity {V : Type} [MeasurableSpace V] (μ : Measure V)
    {h : ℕ} (E : Set (Finset V)) (W : Fin h → Set V) :
    densSet μ {v : Fin h → V | Finset.univ.image v ∈ E} W = edgeDensity μ E W := by
  unfold densSet edgeDensity
  rw [nuSet_eq_nuMeas]

lemma isSuperregularSet_iff {V : Type} [MeasurableSpace V] (μ : Measure V)
    {h : ℕ} (E : Set (Finset V)) (X : Fin h → Set V) (γ δ : ℝ) :
    IsSuperregularSet μ {v : Fin h → V | Finset.univ.image v ∈ E} X γ δ ↔
      IsSuperregular μ E X γ δ := by
  unfold IsSuperregularSet IsSuperregular
  simp_rw [densSet_eq_edgeDensity]

lemma prodMeas_nonneg {V : Type} [MeasurableSpace V] (μ : Measure V)
    {h : ℕ} (W : Fin h → Set V) : 0 ≤ prodMeas μ W :=
  Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have h3 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h4 : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := ih
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul h2 h4 h3 (le_trans h1 h2)

lemma nuSet_le_prodMeas {V : Type} [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ]
    {h : ℕ} (R : Set (Fin h → V)) (W : Fin h → Set V) :
    nuSet μ R W ≤ prodMeas μ W := by
  unfold nuSet prodMeas
  have hmono : (Measure.pi (fun _ : Fin h => μ)) (Set.univ.pi W ∩ R) ≤
      (Measure.pi (fun _ : Fin h => μ)) (Set.univ.pi W) := measure_mono Set.inter_subset_left
  rw [Measure.pi_pi] at hmono
  have htop : (∏ i : Fin h, μ (W i)) ≠ ⊤ :=
    ENNReal.prod_ne_top fun i _ => measure_ne_top μ (W i)
  have hR := ENNReal.toReal_mono htop hmono
  rwa [ENNReal.toReal_prod] at hR

lemma densSet_le_one {V : Type} [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ]
    {h : ℕ} (R : Set (Fin h → V)) (W : Fin h → Set V) :
    densSet μ R W ≤ 1 := by
  unfold densSet
  rcases eq_or_lt_of_le (prodMeas_nonneg μ W) with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · rw [div_le_one hpos]; exact nuSet_le_prodMeas μ R W

lemma nuSet_partition_sum {V : Type} [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ]
    {h t : ℕ} (R : Set (Fin h → V)) (hR : MeasurableSet R)
    (U : Fin t → Set V) (hUm : ∀ i, MeasurableSet (U i))
    (hUd : Pairwise (Function.onFun Disjoint U))
    (hUu : (⋃ i, U i) = Set.univ) :
    ((Measure.pi (fun _ : Fin h => μ)) R).toReal =
      ∑ f : Fin h → Fin t, nuSet μ R (fun i => U (f i)) := by
  have hunion : R = ⋃ f : Fin h → Fin t, (Set.univ.pi (fun i => U (f i)) ∩ R) := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hv
      have hch : ∀ i : Fin h, ∃ j : Fin t, v i ∈ U j := fun i => by
        have : v i ∈ ⋃ j, U j := by rw [hUu]; trivial
        exact Set.mem_iUnion.mp this
      choose f hf using hch
      exact ⟨f, hf, hv⟩
    · rintro ⟨_, _, hv⟩; exact hv
  have hdisj : Pairwise (Function.onFun Disjoint fun f : Fin h → Fin t =>
      Set.univ.pi (fun i => U (f i)) ∩ R) := by
    intro f g hfg
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro v hvf hvg
    have hex : ∃ i, f i ≠ g i := by
      by_contra hall; push_neg at hall; exact hfg (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Set.disjoint_left.mp (hUd hi) (hvf.1 i (Set.mem_univ i)) (hvg.1 i (Set.mem_univ i))
  have hmeas : ∀ f : Fin h → Fin t, MeasurableSet (Set.univ.pi (fun i => U (f i)) ∩ R) :=
    fun f => (MeasurableSet.univ_pi fun i => hUm (f i)).inter hR
  have hm : (Measure.pi (fun _ : Fin h => μ)) R =
      ∑ f : Fin h → Fin t, (Measure.pi (fun _ : Fin h => μ)) (Set.univ.pi (fun i => U (f i)) ∩ R) := by
    conv_lhs => rw [hunion]
    rw [measure_iUnion hdisj hmeas, tsum_fintype]
  rw [hm, ENNReal.toReal_sum (fun f _ => measure_ne_top _ _)]
  rfl

lemma nuSet_union_blocks {V : Type} [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ]
    {h m : ℕ} (R : Set (Fin h → V)) (hR : MeasurableSet R)
    (B : Fin h → Fin m → Set V)
    (hBm : ∀ i j, MeasurableSet (B i j))
    (hBd : ∀ i, Pairwise (Function.onFun Disjoint (B i))) :
    nuSet μ R (fun i => ⋃ j : Fin m, B i j) =
      ∑ f : Fin h → Fin m, nuSet μ R (fun i => B i (f i)) := by
  have hunion : Set.univ.pi (fun i => ⋃ j : Fin m, B i j) ∩ R =
      ⋃ f : Fin h → Fin m, (Set.univ.pi (fun i => B i (f i)) ∩ R) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_iUnion]
    constructor
    · rintro ⟨hv, hR'⟩
      choose f hf using hv
      exact ⟨f, hf, hR'⟩
    · rintro ⟨f, hf, hR'⟩
      exact ⟨fun i => ⟨f i, hf i⟩, hR'⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun f : Fin h → Fin m =>
      Set.univ.pi (fun i => B i (f i)) ∩ R) := by
    intro f g hfg
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro v hvf hvg
    have hex : ∃ i, f i ≠ g i := by
      by_contra hall; push_neg at hall; exact hfg (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Set.disjoint_left.mp (hBd i hi) (hvf.1 i (Set.mem_univ i)) (hvg.1 i (Set.mem_univ i))
  have hmeas : ∀ f : Fin h → Fin m, MeasurableSet (Set.univ.pi (fun i => B i (f i)) ∩ R) :=
    fun f => (MeasurableSet.univ_pi fun i => hBm i (f i)).inter hR
  unfold nuSet
  rw [hunion, measure_iUnion hdisj hmeas, tsum_fintype,
    ENNReal.toReal_sum (fun f _ => measure_ne_top _ _)]

lemma exists_perm_comp_eq_of_inj {t h : ℕ} (a b : Fin h → Fin t)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ τ : Equiv.Perm (Fin t), ∀ i : Fin h, τ (a i) = b i := by
  let S : Finset (Fin t) := Finset.univ.image a
  let T : Finset (Fin t) := Finset.univ.image b
  have hScard : S.card = h := by rw [Finset.card_image_of_injective _ ha, Finset.card_fin]
  have hTcard : T.card = h := by rw [Finset.card_image_of_injective _ hb, Finset.card_fin]
  have hScomp : (Sᶜ : Finset (Fin t)).card = (Tᶜ : Finset (Fin t)).card := by
    rw [Finset.card_compl, Finset.card_compl, hScard, hTcard]
  let eC : (Sᶜ : Finset (Fin t)) ≃ (Tᶜ : Finset (Fin t)) :=
    (Finset.equivFin Sᶜ).trans (Equiv.cast (congrArg Fin hScomp) |>.trans (Finset.equivFin Tᶜ).symm)
  let eST : S ≃ T :=
    { toFun := fun x =>
        let i := Classical.choose (Finset.mem_image.mp x.2)
        ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i)⟩
      invFun := fun y =>
        let i := Classical.choose (Finset.mem_image.mp y.2)
        ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
      left_inv := fun x => by
        ext
        dsimp
        set i := Classical.choose (Finset.mem_image.mp x.2)
        have hi : a i = x.1 := (Classical.choose_spec (Finset.mem_image.mp x.2)).2
        set j := Classical.choose (Finset.mem_image.mp (Finset.mem_image_of_mem b (Finset.mem_univ i)))
        have hj : b j = b i :=
          (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem b (Finset.mem_univ i)))).2
        rw [hb hj, hi]
      right_inv := fun y => by
        ext
        dsimp
        set i := Classical.choose (Finset.mem_image.mp y.2)
        have hi : b i = y.1 := (Classical.choose_spec (Finset.mem_image.mp y.2)).2
        set j := Classical.choose (Finset.mem_image.mp (Finset.mem_image_of_mem a (Finset.mem_univ i)))
        have hj : a j = a i :=
          (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem a (Finset.mem_univ i)))).2
        rw [ha hj, hi] }
  let τ : Equiv.Perm (Fin t) :=
    { toFun := fun x => if hx : x ∈ S then (eST ⟨x, hx⟩).1 else (eC ⟨x, Finset.mem_compl.mpr hx⟩).1
      invFun := fun y => if hy : y ∈ T then (eST.symm ⟨y, hy⟩).1 else (eC.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceDIte, (eST ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hnot : (eC ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ T :=
            Finset.mem_compl.mp (eC ⟨x, Finset.mem_compl.mpr hx⟩).2
          simp only [hx, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun y => by
        by_cases hy : y ∈ T
        · simp only [hy, ↓reduceDIte, (eST.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hnot : (eC.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ S :=
            Finset.mem_compl.mp (eC.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
          simp only [hy, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨τ, fun i => ?_⟩
  have hai : a i ∈ S := Finset.mem_image_of_mem a (Finset.mem_univ i)
  simp only [τ, Equiv.coe_fn_mk, hai, ↓reduceDIte, eST]
  set j := Classical.choose (Finset.mem_image.mp hai)
  have hj : a j = a i := (Classical.choose_spec (Finset.mem_image.mp hai)).2
  rw [ha hj]

lemma card_perm_comp_eq_ge {t h : ℕ} (a b : Fin h → Fin t)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (Fintype.card (Equiv.Perm (Fin t)) : ℝ) ≤
      (t : ℝ) ^ h * ((Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => ∀ i, σ (a i) = b i)).card : ℝ) := by
  let InjSet : Finset (Fin h → Fin t) := Finset.univ.filter Function.Injective
  have hsame : ∀ g ∈ InjSet,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => ∀ i, σ (a i) = g i)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => ∀ i, σ (a i) = b i)).card := by
    intro g hg
    have hginj : Function.Injective g := (Finset.mem_filter.mp hg).2
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq_of_inj g b hginj hb
    refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, fun i => ?_⟩
      simp only [Equiv.Perm.mul_apply, hσ.2 i, hτ i]
    · intro σ₁ _ σ₂ _ heq
      exact mul_left_cancel heq
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨τ⁻¹ * σ, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i => ?_⟩
      have h1 : τ (g i) = σ (a i) := (hτ i).trans (hσ.2 i).symm
      have h2 := congrArg (fun x => τ⁻¹ x) h1
      simpa [Equiv.Perm.mul_apply] using h2.symm
  have hpart : Fintype.card (Equiv.Perm (Fin t)) =
      ∑ g ∈ InjSet, (Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => ∀ i, σ (a i) = g i)).card := by
    have hcard : (Finset.univ : Finset (Equiv.Perm (Fin t))).card =
        ∑ g ∈ InjSet, (Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => (fun i => σ (a i)) = g)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff, InjSet]
        exact ⟨fun i => σ (a i), σ.injective.comp ha, rfl⟩
      · intro g₁ _ g₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro σ h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [← Finset.card_univ, hcard]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1; ext σ; simp [funext_iff]
  rw [hpart, Finset.sum_congr rfl hsame, Finset.sum_const, smul_eq_mul]
  have hInj_le : InjSet.card ≤ t ^ h := by
    calc InjSet.card ≤ (Finset.univ : Finset (Fin h → Fin t)).card := Finset.card_filter_le _ _
      _ = t ^ h := by simp
  have hnat : InjSet.card * (Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => ∀ i, σ (a i) = b i)).card ≤
      t ^ h * (Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => ∀ i, σ (a i) = b i)).card :=
    Nat.mul_le_mul_right _ hInj_le
  exact_mod_cast hnat

lemma card_not_injective_le (h t : ℕ) :
    ((Finset.univ : Finset (Fin h → Fin t)).filter (fun f => ¬ Function.Injective f)).card ≤
      h * h * t ^ (h - 1) := by
  by_cases hh : h = 0
  · subst hh
    have hempty : (Finset.univ.filter (fun f : Fin 0 → Fin t => ¬ Function.Injective f)) = ∅ := by
      ext f; simp [Function.Injective]
    rw [hempty]; simp
  have hsub : (Finset.univ : Finset (Fin h → Fin t)).filter (fun f => ¬ Function.Injective f) ⊆
      (Finset.univ.filter (fun p : Fin h × Fin h => p.1 ≠ p.2)).biUnion
        (fun p => Finset.univ.filter (fun f : Fin h → Fin t => f p.1 = f p.2)) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    have hnot := hf.2
    unfold Function.Injective at hnot
    push_neg at hnot
    obtain ⟨i, j, hij, hne⟩ := hnot
    rw [Finset.mem_biUnion]
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  have hpair_card : ∀ p : Fin h × Fin h, p.1 ≠ p.2 →
      (Finset.univ.filter (fun f : Fin h → Fin t => f p.1 = f p.2)).card = t ^ (h - 1) := by
    intro p hp
    let S : Finset (Fin h) := Finset.univ.erase p.2
    have hScard : S.card = h - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hp1S : p.1 ∈ S := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩
    have hbij : (Finset.univ.filter (fun f : Fin h → Fin t => f p.1 = f p.2)).card =
        (Finset.univ : Finset (S → Fin t)).card := by
      refine Finset.card_bij (fun f _ x => f x.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ hf₁ f₂ hf₂ heq
        rw [Finset.mem_filter] at hf₁ hf₂
        funext i
        by_cases hi : i = p.2
        · subst hi
          rw [← hf₁.2, ← hf₂.2]
          exact congrFun heq ⟨p.1, hp1S⟩
        · exact congrFun heq ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩
      · intro g _
        refine ⟨fun i => if hi : i = p.2 then g ⟨p.1, hp1S⟩ else g ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩,
          ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp [hp]
        · funext x
          have hne : x.1 ≠ p.2 := (Finset.mem_erase.mp x.2).1
          simp [hne]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hScard]
  calc ((Finset.univ : Finset (Fin h → Fin t)).filter (fun f => ¬ Function.Injective f)).card
      ≤ ((Finset.univ.filter (fun p : Fin h × Fin h => p.1 ≠ p.2)).biUnion
          (fun p => Finset.univ.filter (fun f : Fin h → Fin t => f p.1 = f p.2))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin h × Fin h => p.1 ≠ p.2),
          (Finset.univ.filter (fun f : Fin h → Fin t => f p.1 = f p.2)).card :=
        Finset.card_biUnion_le
    _ = ∑ p ∈ Finset.univ.filter (fun p : Fin h × Fin h => p.1 ≠ p.2), t ^ (h - 1) :=
        Finset.sum_congr rfl fun p hp => hpair_card p (Finset.mem_filter.mp hp).2
    _ = (Finset.univ.filter (fun p : Fin h × Fin h => p.1 ≠ p.2)).card * t ^ (h - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (h * h) * t ^ (h - 1) := by
        apply Nat.mul_le_mul_right
        calc (Finset.univ.filter (fun p : Fin h × Fin h => p.1 ≠ p.2)).card
            ≤ (Finset.univ : Finset (Fin h × Fin h)).card := Finset.card_filter_le _ _
          _ = h * h := by simp

lemma lemma_6_2_set {V : Type} [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ] [NoAtoms μ]
    (h : ℕ) (hh : 1 ≤ h) (hμpos : 0 < (μ Set.univ).toReal)
    (R : Set (Fin h → V)) (hR : MeasurableSet R) :
    ∃ P : Fin h → Set V,
      (∀ i, MeasurableSet (P i)) ∧
      Pairwise (Function.onFun Disjoint P) ∧
      (⋃ i, P i) = Set.univ ∧
      (∀ i, (μ (P i)).toReal = (μ Set.univ).toReal / (h : ℝ)) ∧
      densSet μ R P ≥ (((Measure.pi (fun _ : Fin h => μ)) R).toReal / ((μ Set.univ).toReal ^ h)) / 2 := by
  set dG := ((Measure.pi (fun _ : Fin h => μ)) R).toReal / ((μ Set.univ).toReal ^ h)
  have hμh_pos : 0 < (μ Set.univ).toReal ^ h := pow_pos hμpos h
  have hdG_nonneg : 0 ≤ dG := div_nonneg ENNReal.toReal_nonneg hμh_pos.le
  rcases eq_or_lt_of_le hdG_nonneg with hdG0 | hdG_pos
  · obtain ⟨P, hPm, hPd, hPu, hPv⟩ := exists_equipartition_measure μ MeasurableSet.univ hh
    refine ⟨P, hPm, hPd, hPu, hPv, ?_⟩
    rw [← hdG0, zero_div]
    unfold densSet
    exact div_nonneg ENNReal.toReal_nonneg (prodMeas_nonneg μ P)
  · let m : ℕ := max 1 (Nat.ceil (2 * (h : ℝ) / dG))
    have hm1 : 1 ≤ m := le_max_left _ _
    have hm_ge : 2 * (h : ℝ) / dG ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
    let t : ℕ := h * m
    have ht1 : 1 ≤ t := Nat.mul_pos (by omega) hm1
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨U, hUm, hUd, hUu, hUv⟩ := exists_equipartition_measure μ MeasurableSet.univ ht1
    have hsum_all := nuSet_partition_sum μ R hR U hUm hUd hUu
    let InjSet : Finset (Fin h → Fin t) := Finset.univ.filter Function.Injective
    let NonInjSet : Finset (Fin h → Fin t) := Finset.univ.filter (fun f => ¬ Function.Injective f)
    have hsplit : ∑ f : Fin h → Fin t, nuSet μ R (fun i => U (f i)) =
        (∑ f ∈ InjSet, nuSet μ R (fun i => U (f i))) +
        (∑ f ∈ NonInjSet, nuSet μ R (fun i => U (f i))) := by
      simpa [InjSet, NonInjSet] using (Finset.sum_filter_add_sum_filter_not Finset.univ
        Function.Injective (fun f => nuSet μ R (fun i => U (f i)))).symm
    have hnoninj_le : ∑ f ∈ NonInjSet, nuSet μ R (fun i => U (f i)) ≤
        (dG / 2) * (μ Set.univ).toReal ^ h := by
      have hterm : ∀ f ∈ NonInjSet, nuSet μ R (fun i => U (f i)) ≤
          ((μ Set.univ).toReal / (t : ℝ)) ^ h := by
        intro f _
        calc nuSet μ R (fun i => U (f i))
            ≤ prodMeas μ (fun i => U (f i)) := nuSet_le_prodMeas μ R _
          _ = ((μ Set.univ).toReal / (t : ℝ)) ^ h := by
              simp [prodMeas, hUv, Finset.prod_const, div_pow]
      have h1 : ∑ f ∈ NonInjSet, nuSet μ R (fun i => U (f i)) ≤
          (NonInjSet.card : ℝ) * ((μ Set.univ).toReal / (t : ℝ)) ^ h := by
        calc ∑ f ∈ NonInjSet, nuSet μ R (fun i => U (f i))
            ≤ ∑ _ ∈ NonInjSet, ((μ Set.univ).toReal / (t : ℝ)) ^ h := Finset.sum_le_sum hterm
          _ = (NonInjSet.card : ℝ) * ((μ Set.univ).toReal / (t : ℝ)) ^ h := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcardR : (NonInjSet.card : ℝ) ≤ (h : ℝ) * (h : ℝ) * (t : ℝ) ^ (h - 1) := by
        exact_mod_cast card_not_injective_le h t
      have hpow_split : (t : ℝ) ^ (h - 1) / (t : ℝ) ^ h = ((t : ℝ))⁻¹ := by
        have htne : (t : ℝ) ≠ 0 := htpos.ne'
        conv_lhs => rhs; rw [show h = (h - 1) + 1 by omega, pow_succ]
        field_simp
      have hfrac : (h : ℝ) * (h : ℝ) / (t : ℝ) ≤ dG / 2 := by
        have ht_eq : (t : ℝ) = (h : ℝ) * (m : ℝ) := by exact_mod_cast rfl
        rw [ht_eq]
        have h2 : 2 * (h : ℝ) ≤ (m : ℝ) * dG := (div_le_iff₀ hdG_pos).mp hm_ge
        rw [div_le_div_iff₀ (mul_pos hhpos hmpos) (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      calc ∑ f ∈ NonInjSet, nuSet μ R (fun i => U (f i))
          ≤ (NonInjSet.card : ℝ) * ((μ Set.univ).toReal / (t : ℝ)) ^ h := h1
        _ ≤ ((h : ℝ) * (h : ℝ) * (t : ℝ) ^ (h - 1)) * (((μ Set.univ).toReal ^ h) / (t : ℝ) ^ h) := by
            rw [div_pow]
            exact mul_le_mul_of_nonneg_right hcardR (div_nonneg hμh_pos.le (pow_nonneg htpos.le h))
        _ = ((h : ℝ) * (h : ℝ) * ((t : ℝ) ^ (h - 1) / (t : ℝ) ^ h)) * (μ Set.univ).toReal ^ h := by ring
        _ = ((h : ℝ) * (h : ℝ) / (t : ℝ)) * (μ Set.univ).toReal ^ h := by
            rw [hpow_split, div_eq_mul_inv]
        _ ≤ (dG / 2) * (μ Set.univ).toReal ^ h :=
            mul_le_mul_of_nonneg_right hfrac hμh_pos.le
    have hinj_ge : (dG / 2) * (μ Set.univ).toReal ^ h ≤
        ∑ f ∈ InjSet, nuSet μ R (fun i => U (f i)) := by
      have hR_eq : ((Measure.pi (fun _ : Fin h => μ)) R).toReal = dG * (μ Set.univ).toReal ^ h := by
        dsimp [dG]; field_simp
      linarith [hsum_all, hsplit, hnoninj_le]
    let P : Equiv.Perm (Fin t) → Fin h → Set V := fun σ i =>
      ⋃ j : Fin m, U (σ (finProdFinEquiv (i, j)))
    have hP_meas : ∀ σ i, MeasurableSet (P σ i) := fun σ i =>
      MeasurableSet.iUnion fun j => hUm _
    have hP_disj : ∀ σ, Pairwise (Function.onFun Disjoint (P σ)) := by
      intro σ i₁ i₂ hne
      dsimp only [Function.onFun, P]
      rw [Set.disjoint_iUnion_left]
      intro j₁
      rw [Set.disjoint_iUnion_right]
      intro j₂
      apply hUd
      intro heq
      have hpair := finProdFinEquiv.injective (σ.injective heq)
      exact hne (congrArg Prod.fst hpair)
    have hP_union : ∀ σ, (⋃ i, P σ i) = Set.univ := by
      intro σ
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, P]
      have hx : x ∈ ⋃ k, U k := by rw [hUu]; trivial
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      obtain ⟨⟨i, j⟩, hij⟩ := finProdFinEquiv.surjective (σ.symm k)
      refine ⟨i, j, ?_⟩
      rwa [hij, Equiv.apply_symm_apply]
    have hP_val : ∀ σ i, (μ (P σ i)).toReal = (μ Set.univ).toReal / (h : ℝ) := by
      intro σ i
      have hdj : Pairwise (Function.onFun Disjoint fun j : Fin m => U (σ (finProdFinEquiv (i, j)))) := by
        intro j₁ j₂ hne
        dsimp only [Function.onFun]
        apply hUd
        intro heq
        have hpair := finProdFinEquiv.injective (σ.injective heq)
        exact hne (congrArg Prod.snd hpair)
      dsimp only [P]
      rw [measure_iUnion hdj (fun j => hUm _), tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      simp only [hUv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have ht_eq : (t : ℝ) = (h : ℝ) * (m : ℝ) := by exact_mod_cast rfl
      rw [ht_eq]
      have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
      have hhne : (h : ℝ) ≠ 0 := hhpos.ne'
      field_simp
    have hnu_P : ∀ σ, nuSet μ R (P σ) =
        ∑ f : Fin h → Fin m, nuSet μ R (fun i => U (σ (finProdFinEquiv (i, f i)))) := by
      intro σ
      refine nuSet_union_blocks μ R hR (fun i j => U (σ (finProdFinEquiv (i, j))))
        (fun i j => hUm _) (fun i j₁ j₂ hne => ?_)
      dsimp only [Function.onFun]
      apply hUd
      intro heq
      exact hne (congrArg Prod.snd (finProdFinEquiv.injective (σ.injective heq)))
    have havg : (Fintype.card (Equiv.Perm (Fin t)) : ℝ) *
        ((dG / 2) * ((μ Set.univ).toReal / (h : ℝ)) ^ h) ≤
        ∑ σ : Equiv.Perm (Fin t), nuSet μ R (P σ) := by
      simp_rw [hnu_P]
      rw [Finset.sum_comm]
      have hterm_f : ∀ f : Fin h → Fin m,
          (Fintype.card (Equiv.Perm (Fin t)) : ℝ) / (t : ℝ) ^ h *
            (∑ g ∈ InjSet, nuSet μ R (fun i => U (g i))) ≤
          ∑ σ : Equiv.Perm (Fin t), nuSet μ R (fun i => U (σ (finProdFinEquiv (i, f i)))) := by
        intro f
        let a : Fin h → Fin t := fun i => finProdFinEquiv (i, f i)
        have ha : Function.Injective a := by
          intro i₁ i₂ heq
          exact congrArg Prod.fst (finProdFinEquiv.injective heq)
        have hgroup : ∑ σ : Equiv.Perm (Fin t), nuSet μ R (fun i => U (σ (a i))) =
            ∑ g ∈ InjSet, ((Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => ∀ i, σ (a i) = g i)).card : ℝ) *
              nuSet μ R (fun i => U (g i)) := by
          have hfiber := Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (Equiv.Perm (Fin t))))
            (t := InjSet)
            (g := fun σ => fun i => σ (a i))
            (f := fun σ => nuSet μ R (fun i => U (σ (a i))))
            (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective.comp ha⟩)
          rw [← hfiber]
          refine Finset.sum_congr rfl fun g _ => ?_
          have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => (fun i => σ (a i)) = g),
              nuSet μ R (fun i => U (σ (a i))) =
              ∑ _ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => ∀ i, σ (a i) = g i),
              nuSet μ R (fun i => U (g i)) := by
            refine Finset.sum_congr ?_ fun σ hσ => ?_
            · ext σ; simp [funext_iff]
            · rw [Finset.mem_filter] at hσ
              congr 1; funext i; rw [hσ.2 i]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        rw [hgroup, Finset.mul_sum]
        refine Finset.sum_le_sum fun g hg => ?_
        have hginj : Function.Injective g := (Finset.mem_filter.mp hg).2
        have hle_cnt : (Fintype.card (Equiv.Perm (Fin t)) : ℝ) / (t : ℝ) ^ h ≤
            ((Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => ∀ i, σ (a i) = g i)).card : ℝ) := by
          rw [div_le_iff₀ (pow_pos htpos h), mul_comm]
          exact card_perm_comp_eq_ge a g ha hginj
        exact mul_le_mul_of_nonneg_right hle_cnt ENNReal.toReal_nonneg
      calc (Fintype.card (Equiv.Perm (Fin t)) : ℝ) *
            ((dG / 2) * ((μ Set.univ).toReal / (h : ℝ)) ^ h)
          = (m : ℝ) ^ h * ((Fintype.card (Equiv.Perm (Fin t)) : ℝ) / (t : ℝ) ^ h *
              ((dG / 2) * (μ Set.univ).toReal ^ h)) := by
            have ht_eq : (t : ℝ) = (h : ℝ) * (m : ℝ) := by exact_mod_cast rfl
            rw [ht_eq, mul_pow, div_pow]
            have hmne : (m : ℝ) ^ h ≠ 0 := (pow_pos hmpos h).ne'
            have hhne : (h : ℝ) ^ h ≠ 0 := (pow_pos hhpos h).ne'
            field_simp
        _ ≤ (m : ℝ) ^ h * ((Fintype.card (Equiv.Perm (Fin t)) : ℝ) / (t : ℝ) ^ h *
              (∑ g ∈ InjSet, nuSet μ R (fun i => U (g i)))) := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hmpos.le h)
            apply mul_le_mul_of_nonneg_left hinj_ge (div_nonneg (Nat.cast_nonneg _) (pow_nonneg htpos.le h))
        _ = ∑ _ : Fin h → Fin m,
              ((Fintype.card (Equiv.Perm (Fin t)) : ℝ) / (t : ℝ) ^ h *
                (∑ g ∈ InjSet, nuSet μ R (fun i => U (g i)))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ f : Fin h → Fin m,
              ∑ σ : Equiv.Perm (Fin t), nuSet μ R (fun i => U (σ (finProdFinEquiv (i, f i)))) :=
            Finset.sum_le_sum fun f _ => hterm_f f
    have hex_σ : ∃ σ : Equiv.Perm (Fin t),
        (dG / 2) * ((μ Set.univ).toReal / (h : ℝ)) ^ h ≤ nuSet μ R (P σ) := by
      by_contra hall
      push_neg at hall
      have hlt : ∑ σ : Equiv.Perm (Fin t), nuSet μ R (P σ) <
          ∑ _ : Equiv.Perm (Fin t), ((dG / 2) * ((μ Set.univ).toReal / (h : ℝ)) ^ h) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ => hall σ
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
      linarith
    obtain ⟨σ, hσ⟩ := hex_σ
    refine ⟨P σ, hP_meas σ, hP_disj σ, hP_union σ, hP_val σ, ?_⟩
    unfold densSet
    have hprod_eq : prodMeas μ (P σ) = ((μ Set.univ).toReal / (h : ℝ)) ^ h := by
      simp [prodMeas, hP_val σ, Finset.prod_const, div_pow]
    rw [hprod_eq, ge_iff_le, le_div_iff₀ (pow_pos (div_pos hμpos hhpos) h)]
    exact hσ

/-- Corrected Lemma 6.3 on a general measurable set R ⊆ (Fin h → V). -/
lemma lemma_6_3_corrected_set {V : Type} [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ]
    {h : ℕ} (R : Set (Fin h → V)) (hR : MeasurableSet R)
    (W : Fin h → Set V) (hWm : ∀ i, MeasurableSet (W i))
    (hWpos : 0 < prodMeas μ W)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ)
    (hc4 : 4 * δ ≤ densSet μ R W)
    (hnot : ¬ IsSuperregularSet μ R W γ δ) :
    ∃ Z : Fin h → Set V,
      (∀ i, MeasurableSet (Z i)) ∧
      (∀ i, Z i ⊆ W i) ∧
      prodMeas μ Z ≥ (δ * γ / (2 : ℝ) ^ h) * prodMeas μ W ∧
      densSet μ R Z ≥ densSet μ R W * (1 + γ / 2) := by
  unfold IsSuperregularSet at hnot
  push_neg at hnot
  obtain ⟨Y, hYm, hYW, hYprod, hYdens⟩ := hnot
  set P := prodMeas μ W
  set Q := prodMeas μ Y
  set c := densSet μ R W
  have hQpos : 0 < Q := by nlinarith
  have hQltP : Q < P := by
    by_contra hge
    push_neg at hge
    have hQleP : Q ≤ P := by
      dsimp only [Q, P, prodMeas]
      exact prod_le_prod_real _ _ _ (fun i _ => ENNReal.toReal_nonneg) fun i _ =>
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hYW i))
    have hQeqP : Q = P := le_antisymm hQleP hge
    have hdiff0 : ∀ i, μ (W i \ Y i) = 0 := by
      intro i
      have hWi_pos : 0 < (μ (W i)).toReal := by
        by_contra h0
        have h0' : (μ (W i)).toReal = 0 := le_antisymm (not_lt.mp h0) ENNReal.toReal_nonneg
        have : P = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0'
        linarith
      have hYi_eq : (μ (Y i)).toReal = (μ (W i)).toReal := by
        by_contra hne
        have hlt : (μ (Y i)).toReal < (μ (W i)).toReal :=
          lt_of_le_of_ne (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hYW i))) hne
        have hprod_lt : Q < P := by
          have h1 : Q = (μ (Y i)).toReal * ∏ j ∈ Finset.univ.erase i, (μ (Y j)).toReal :=
            (Finset.mul_prod_erase Finset.univ (fun j => (μ (Y j)).toReal) (Finset.mem_univ i)).symm
          have h2 : P = (μ (W i)).toReal * ∏ j ∈ Finset.univ.erase i, (μ (W j)).toReal :=
            (Finset.mul_prod_erase Finset.univ (fun j => (μ (W j)).toReal) (Finset.mem_univ i)).symm
          have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase i, (μ (W j)).toReal := by
            rw [h2] at hWpos
            nlinarith [Finset.prod_nonneg (s := Finset.univ.erase i) (f := fun j => (μ (W j)).toReal)
              (fun _ _ => ENNReal.toReal_nonneg)]
          have hrest_le : ∏ j ∈ Finset.univ.erase i, (μ (Y j)).toReal ≤
              ∏ j ∈ Finset.univ.erase i, (μ (W j)).toReal :=
            prod_le_prod_real _ _ _ (fun j _ => ENNReal.toReal_nonneg) fun j _ =>
              ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hYW j))
          have hmul : (μ (Y i)).toReal * ∏ j ∈ Finset.univ.erase i, (μ (Y j)).toReal <
              (μ (W i)).toReal * ∏ j ∈ Finset.univ.erase i, (μ (W j)).toReal :=
            calc (μ (Y i)).toReal * ∏ j ∈ Finset.univ.erase i, (μ (Y j)).toReal
                ≤ (μ (Y i)).toReal * ∏ j ∈ Finset.univ.erase i, (μ (W j)).toReal :=
                  mul_le_mul_of_nonneg_left hrest_le ENNReal.toReal_nonneg
              _ < (μ (W i)).toReal * ∏ j ∈ Finset.univ.erase i, (μ (W j)).toReal :=
                  mul_lt_mul_of_pos_right hlt hrest_pos
          linarith
        linarith
      have htr : (μ (W i \ Y i)).toReal = 0 := by
        rw [toReal_measure_diff μ (hYW i) (hYm i), hYi_eq, sub_self]
      exact (ENNReal.toReal_eq_zero_iff (μ (W i \ Y i))).mp htr |>.resolve_right (measure_ne_top μ _)
    have hnu_eq : nuSet μ R Y = nuSet μ R W := by
      have hae : (Measure.pi (fun _ : Fin h => μ)) ((Set.univ.pi W \ Set.univ.pi Y) ∩ R) = 0 := by
        refine measure_mono_null (t := ⋃ i : Fin h, {v : Fin h → V | v i ∈ W i \ Y i}) ?_ ?_
        · intro v hv
          have hv' := hv.1
          simp only [Set.mem_diff, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hv'
          obtain ⟨i, hi⟩ := hv'.2
          exact Set.mem_iUnion.mpr ⟨i, hv'.1 i, hi⟩
        · refine measure_iUnion_null fun i => ?_
          have hset : {v : Fin h → V | v i ∈ W i \ Y i} =
              Set.univ.pi (fun j => if j = i then W i \ Y i else Set.univ) := by
            ext v; simp [Set.mem_pi]
          rw [hset, Measure.pi_pi]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hdiff0 i])
      have hsplitR : Set.univ.pi W ∩ R = (Set.univ.pi Y ∩ R) ∪ ((Set.univ.pi W \ Set.univ.pi Y) ∩ R) := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff]
        constructor
        · intro ⟨hw, hr⟩
          by_cases hy : v ∈ Set.univ.pi Y
          · exact Or.inl ⟨hy, hr⟩
          · exact Or.inr ⟨⟨hw, hy⟩, hr⟩
        · rintro (⟨hy, hr⟩ | ⟨⟨hw, _⟩, hr⟩)
          · exact ⟨fun i _ => hYW i (hy i (Set.mem_univ i)), hr⟩
          · exact ⟨hw, hr⟩
      unfold nuSet
      congr 1
      rw [hsplitR]
      have hle1 : (Measure.pi (fun _ : Fin h => μ)) (Set.univ.pi Y ∩ R) ≤
          (Measure.pi (fun _ : Fin h => μ)) ((Set.univ.pi Y ∩ R) ∪ ((Set.univ.pi W \ Set.univ.pi Y) ∩ R)) :=
        measure_mono Set.subset_union_left
      have hle2 : (Measure.pi (fun _ : Fin h => μ)) ((Set.univ.pi Y ∩ R) ∪ ((Set.univ.pi W \ Set.univ.pi Y) ∩ R)) ≤
          (Measure.pi (fun _ : Fin h => μ)) (Set.univ.pi Y ∩ R) := by
        calc (Measure.pi (fun _ : Fin h => μ)) ((Set.univ.pi Y ∩ R) ∪ ((Set.univ.pi W \ Set.univ.pi Y) ∩ R))
            ≤ (Measure.pi (fun _ : Fin h => μ)) (Set.univ.pi Y ∩ R) +
              (Measure.pi (fun _ : Fin h => μ)) ((Set.univ.pi W \ Set.univ.pi Y) ∩ R) := measure_union_le _ _
          _ = (Measure.pi (fun _ : Fin h => μ)) (Set.univ.pi Y ∩ R) := by rw [hae, add_zero]
      exact le_antisymm hle1 hle2
    have hdens_eq : densSet μ R Y = c := by
      dsimp only [c, densSet]; rw [hnu_eq]; exact congrArg (nuSet μ R W / ·) hQeqP
    linarith
  -- Partition each W i into T i true = Y i and T i false = W i \ Y i
  let piece : (Fin h → Bool) → Fin h → Set V := fun s i => if s i then Y i else W i \ Y i
  have hpiece_m : ∀ s i, MeasurableSet (piece s i) := fun s i => by
    dsimp [piece]; cases s i <;> [exact (hWm i).diff (hYm i); exact hYm i]
  have hpiece_sub : ∀ s i, piece s i ⊆ W i := fun s i => by
    dsimp [piece]; cases s i <;> [exact Set.diff_subset; exact hYW i]
  let allTrue : Fin h → Bool := fun _ => true
  have hpiece_allTrue : piece allTrue = Y := by funext i; simp [piece, allTrue]
  have hnu_sum : nuSet μ R W = ∑ s : Fin h → Bool, nuSet μ R (piece s) := by
    have hW_eq : W = fun i => ⋃ b : Bool, (if b then Y i else W i \ Y i) := by
      funext i; ext x; simp only [Set.mem_iUnion]
      constructor
      · intro hx; by_cases hy : x ∈ Y i
        · exact ⟨true, by simpa using hy⟩
        · exact ⟨false, by simp [hx, hy]⟩
      · rintro ⟨b, hb⟩; cases b <;> simp at hb; exact hb.1; exact hYW i hb
    have hdisj : Pairwise (Function.onFun Disjoint fun s : Fin h → Bool => Set.univ.pi (piece s) ∩ R) := by
      intro s₁ s₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      have hex : ∃ i, s₁ i ≠ s₂ i := by by_contra h; push_neg at h; exact hne (funext h)
      obtain ⟨i, hi⟩ := hex
      have h1 := hv₁.1 i (Set.mem_univ i)
      have h2 := hv₂.1 i (Set.mem_univ i)
      dsimp [piece] at h1 h2
      cases hs1 : s₁ i <;> cases hs2 : s₂ i
      · exact hi (hs1.trans hs2.symm)
      · rw [hs1] at h1; rw [hs2] at h2; simp at h1 h2; exact h1.2 h2
      · rw [hs1] at h1; rw [hs2] at h2; simp at h1 h2; exact h2.2 h1
      · exact hi (hs1.trans hs2.symm)
    have hunion : Set.univ.pi W ∩ R = ⋃ s : Fin h → Bool, (Set.univ.pi (piece s) ∩ R) := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_iUnion]
      constructor
      · intro ⟨hw, hr⟩
        refine ⟨fun i => decide (v i ∈ Y i), fun i => ?_, hr⟩
        dsimp [piece]; by_cases hy : v i ∈ Y i <;> simp [hy, hw i]
      · rintro ⟨s, hs, hr⟩
        exact ⟨fun i => hpiece_sub s i (hs i), hr⟩
    unfold nuSet
    rw [hunion, measure_iUnion hdisj (fun s => (MeasurableSet.univ_pi fun i => hpiece_m s i).inter hR),
      tsum_fintype, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  have hprod_sum : P = ∑ s : Fin h → Bool, prodMeas μ (piece s) := by
    have hsplit_i : ∀ i : Fin h, (μ (W i)).toReal = (μ (Y i)).toReal + (μ (W i \ Y i)).toReal := by
      intro i; rw [toReal_measure_diff μ (hYW i) (hYm i)]; ring
    dsimp only [P, prodMeas]
    simp_rw [hsplit_i]
    rw [Fintype.prod_add]
    -- Reindex Finset (Fin h) to Fin h → Bool via characteristic function
    refine Finset.sum_bij (fun S _ i => decide (i ∈ S)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S₁ _ S₂ _ heq
      ext i
      have := congrFun heq i
      simpa using this
    · intro s _
      refine ⟨Finset.univ.filter (fun i => s i = true), Finset.mem_univ _, ?_⟩
      funext i; simp
    · intro S _
      have hsplitS : (∏ i ∈ S, (μ (Y i)).toReal) * (∏ i ∈ Sᶜ, (μ (W i \ Y i)).toReal) =
          ∏ i : Fin h, (μ (piece (fun j => decide (j ∈ S)) i)).toReal := by
        conv_rhs => rw [← Finset.prod_compl_mul_prod S (fun i => (μ (piece (fun j => decide (j ∈ S)) i)).toReal), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => by simp [piece, hi]
        · refine Finset.prod_congr rfl fun i hi => by
            have hni : i ∉ S := Finset.mem_compl.mp hi
            simp [piece, hni]
      exact hsplitS
  set thresh := (δ * γ / (2 : ℝ) ^ h) * P
  let Good : Finset (Fin h → Bool) :=
    (Finset.univ.erase allTrue).filter (fun s => thresh ≤ prodMeas μ (piece s))
  let Small : Finset (Fin h → Bool) :=
    (Finset.univ.erase allTrue).filter (fun s => ¬ (thresh ≤ prodMeas μ (piece s)))
  have hnu_split : nuSet μ R W = nuSet μ R Y + (∑ s ∈ Good, nuSet μ R (piece s)) +
      (∑ s ∈ Small, nuSet μ R (piece s)) := by
    rw [hnu_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ allTrue), hpiece_allTrue,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase allTrue)
        (fun s => thresh ≤ prodMeas μ (piece s)), add_assoc]
  have hnu_Y_lt : nuSet μ R Y < δ * Q := by
    unfold densSet at hYdens
    exact (div_lt_iff₀ hQpos).mp hYdens
  have hSmall_le : ∑ s ∈ Small, nuSet μ R (piece s) ≤ δ * γ * P := by
    have hcard : (Small.card : ℝ) ≤ (2 : ℝ) ^ h := by
      have h1 : Small.card ≤ Fintype.card (Fin h → Bool) := Finset.card_le_univ _
      have h2 : Fintype.card (Fin h → Bool) = 2 ^ h := by simp
      rw [h2] at h1
      exact_mod_cast h1
    calc ∑ s ∈ Small, nuSet μ R (piece s)
        ≤ ∑ s ∈ Small, prodMeas μ (piece s) := Finset.sum_le_sum fun s _ => nuSet_le_prodMeas μ R _
      _ ≤ ∑ _ ∈ Small, thresh := Finset.sum_le_sum fun s hs => le_of_not_ge (Finset.mem_filter.mp hs).2
      _ = (Small.card : ℝ) * thresh := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ h * ((δ * γ / (2 : ℝ) ^ h) * P) := by
          apply mul_le_mul_of_nonneg_right hcard
          exact mul_nonneg (div_nonneg (mul_nonneg hδ0.le hγ0.le) (by positivity)) hWpos.le
      _ = δ * γ * P := by
          have h2ne : ((2 : ℝ) ^ h) ≠ 0 := by positivity
          field_simp
  have hGood_nu : c * P - 2 * δ * Q ≤ ∑ s ∈ Good, nuSet μ R (piece s) := by
    have hnuW : nuSet μ R W = c * P := (div_eq_iff hWpos.ne').mp rfl
    have hγPQ : γ * P ≤ Q := hYprod
    have hdg : δ * γ * P ≤ δ * Q := by nlinarith
    linarith [hnu_split, hnu_Y_lt, hSmall_le, hnuW, hdg]
  have hGood_prod : ∑ s ∈ Good, prodMeas μ (piece s) ≤ P - Q := by
    have h1 : P = Q + ∑ s ∈ Finset.univ.erase allTrue, prodMeas μ (piece s) := by
      rw [hprod_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ allTrue), hpiece_allTrue]
    have h2 : ∑ s ∈ Good, prodMeas μ (piece s) ≤ ∑ s ∈ Finset.univ.erase allTrue, prodMeas μ (piece s) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => prodMeas_nonneg μ _
    linarith
  set target := c * (1 + γ / 2)
  have htarget_le : target * (P - Q) ≤ c * P - 2 * δ * Q := by
    have h1 : c * (1 + γ / 2) * (P - Q) = c * P - c * Q + (c * γ / 2) * (P - Q) := by ring
    -- Check: c * P - 2*δ*Q - (c*(1 + γ/2)*(P - Q))
    -- = (c - 2δ) Q - (cγ/2)(P - Q) ≥ (c/2) Q - (cγ/2)(P - Q)
    -- ≥ (c/2)(γ P) - (cγ/2)(P - Q) = (cγ/2) Q > 0!
    have hγPQ : γ * P ≤ Q := hYprod
    have hc_pos : 0 < c := by linarith
    have h2 : (c * P - 2 * δ * Q) - c * (1 + γ / 2) * (P - Q) =
        (c - 2 * δ) * Q - (c * γ / 2) * (P - Q) := by ring
    have h3 : (c / 2) * Q ≤ (c - 2 * δ) * Q := by nlinarith
    have h4 : (c * γ / 2) * (P - Q) ≤ (c / 2) * Q := by
      have : γ * (P - Q) ≤ Q := by nlinarith
      nlinarith
    have ht_eq : target * (P - Q) = c * (1 + γ / 2) * (P - Q) := rfl
    linarith
  have hex_good : ∃ s ∈ Good, target * prodMeas μ (piece s) ≤ nuSet μ R (piece s) := by
    by_contra hall
    push_neg at hall
    have hsum_lt : ∑ s ∈ Good, nuSet μ R (piece s) ≤ target * ∑ s ∈ Good, prodMeas μ (piece s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s hs => le_of_lt (hall s hs)
    have hGood_ne : Good.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hGood_nu
      have hpos_rhs : 0 < c * P - 2 * δ * Q := by nlinarith
      linarith
    have hsum_strict : ∑ s ∈ Good, nuSet μ R (piece s) < target * ∑ s ∈ Good, prodMeas μ (piece s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_lt_sum_of_nonempty hGood_ne hall
    have ht_nonneg : 0 ≤ target := mul_nonneg (by linarith) (by linarith)
    have hmul : target * ∑ s ∈ Good, prodMeas μ (piece s) ≤ target * (P - Q) :=
      mul_le_mul_of_nonneg_left hGood_prod ht_nonneg
    linarith
  obtain ⟨s, hs, hsdens⟩ := hex_good
  have hsthresh : thresh ≤ prodMeas μ (piece s) := (Finset.mem_filter.mp hs).2
  have hspos : 0 < prodMeas μ (piece s) := by
    have htpos : 0 < thresh := by positivity
    linarith
  refine ⟨piece s, hpiece_m s, hpiece_sub s, hsthresh, ?_⟩
  unfold densSet
  rw [ge_iff_le, le_div_iff₀ hspos]
  exact hsdens

/-! Clean lemma_6_4_set -/

lemma lemma_6_4_set_clean (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) (h : ℕ) (hh : 1 ≤ h) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (V : Type) [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ] [NoAtoms μ],
        0 < (μ Set.univ).toReal →
        ∀ (R : Set (Fin h → V)),
          MeasurableSet R →
          ((Measure.pi (fun _ : Fin h => μ)) R).toReal / ((μ Set.univ).toReal ^ h) ≥ 8 * δ →
          ∃ X : Fin h → Set V,
            (∀ i, MeasurableSet (X i)) ∧
            Pairwise (Function.onFun Disjoint X) ∧
            IsSuperregularSet μ R X γ δ ∧
            prodMeas μ X ≥ α * (μ Set.univ).toReal ^ h := by
  by_cases h8 : 1 < 8 * δ
  · refine ⟨1, zero_lt_one, fun V _ μ _ _ hμpos R _ hdens => ?_⟩
    have hle1 : ((Measure.pi (fun _ : Fin h => μ)) R).toReal / ((μ Set.univ).toReal ^ h) ≤ 1 := by
      have hsub : R ⊆ Set.univ.pi (fun _ : Fin h => (Set.univ : Set V)) := fun _ _ _ _ => trivial
      have hmono := measure_mono (μ := Measure.pi (fun _ : Fin h => μ)) hsub
      rw [Measure.pi_pi] at hmono
      have htop : (∏ _ : Fin h, μ Set.univ) ≠ ⊤ := ENNReal.prod_ne_top fun _ _ => measure_ne_top μ _
      have hR := ENNReal.toReal_mono htop hmono
      rw [ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hR
      exact (div_le_one (pow_pos hμpos h)).mpr hR
    linarith
  push_neg at h8
  by_cases hγ1 : 1 ≤ γ
  · refine ⟨(1 : ℝ) / (h : ℝ) ^ h, by positivity, fun V _ μ _ _ hμpos R hR hdens => ?_⟩
    obtain ⟨W, hWm, hWd, _, hWv, hWdens⟩ := lemma_6_2_set μ h hh hμpos R hR
    have hWprod : prodMeas μ W = (1 / (h : ℝ) ^ h) * (μ Set.univ).toReal ^ h := by
      unfold prodMeas
      simp only [hWv, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
      ring
    have hWpos : 0 < prodMeas μ W := by rw [hWprod]; positivity
    refine ⟨W, hWm, hWd, ?_, by rw [hWprod]⟩
    intro Y hYm hYW hYprod
    have hYleW : prodMeas μ Y ≤ prodMeas μ W := by
      dsimp only [prodMeas]
      exact prod_le_prod_real _ _ _ (fun i _ => ENNReal.toReal_nonneg) fun i _ =>
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hYW i))
    have hYeqW : prodMeas μ Y = prodMeas μ W := le_antisymm hYleW (by nlinarith)
    have hdiff0 : ∀ i, μ (W i \ Y i) = 0 := by
      intro i
      have hWi_pos : 0 < (μ (W i)).toReal := by
        rw [hWv i]; exact div_pos hμpos (Nat.cast_pos.mpr (by omega))
      have hYi_eq : (μ (Y i)).toReal = (μ (W i)).toReal := by
        by_contra hne
        have hlti : (μ (Y i)).toReal < (μ (W i)).toReal :=
          lt_of_le_of_ne (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hYW i))) hne
        have h1 : prodMeas μ Y = (μ (Y i)).toReal * ∏ j ∈ Finset.univ.erase i, (μ (Y j)).toReal :=
          (Finset.mul_prod_erase Finset.univ (fun j => (μ (Y j)).toReal) (Finset.mem_univ i)).symm
        have h2 : prodMeas μ W = (μ (W i)).toReal * ∏ j ∈ Finset.univ.erase i, (μ (W j)).toReal :=
          (Finset.mul_prod_erase Finset.univ (fun j => (μ (W j)).toReal) (Finset.mem_univ i)).symm
        have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase i, (μ (W j)).toReal := by
          rw [h2] at hWpos
          nlinarith [Finset.prod_nonneg (s := Finset.univ.erase i) (f := fun j => (μ (W j)).toReal)
            (fun _ _ => ENNReal.toReal_nonneg)]
        have hrest_le : ∏ j ∈ Finset.univ.erase i, (μ (Y j)).toReal ≤
            ∏ j ∈ Finset.univ.erase i, (μ (W j)).toReal :=
          prod_le_prod_real _ _ _ (fun j _ => ENNReal.toReal_nonneg) fun j _ =>
            ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hYW j))
        have hmul : (μ (Y i)).toReal * ∏ j ∈ Finset.univ.erase i, (μ (Y j)).toReal <
            (μ (W i)).toReal * ∏ j ∈ Finset.univ.erase i, (μ (W j)).toReal :=
          calc (μ (Y i)).toReal * ∏ j ∈ Finset.univ.erase i, (μ (Y j)).toReal
              ≤ (μ (Y i)).toReal * ∏ j ∈ Finset.univ.erase i, (μ (W j)).toReal :=
                mul_le_mul_of_nonneg_left hrest_le ENNReal.toReal_nonneg
            _ < (μ (W i)).toReal * ∏ j ∈ Finset.univ.erase i, (μ (W j)).toReal :=
                mul_lt_mul_of_pos_right hlti hrest_pos
        linarith
      have htr : (μ (W i \ Y i)).toReal = 0 := by
        rw [toReal_measure_diff μ (hYW i) (hYm i), hYi_eq, sub_self]
      exact (ENNReal.toReal_eq_zero_iff (μ (W i \ Y i))).mp htr |>.resolve_right (measure_ne_top μ _)
    have hae : (Measure.pi (fun _ : Fin h => μ)) ((Set.univ.pi W \ Set.univ.pi Y) ∩ R) = 0 := by
      refine measure_mono_null (t := ⋃ i : Fin h, {v : Fin h → V | v i ∈ W i \ Y i}) ?_ ?_
      · intro v hv
        have hv' := hv.1
        simp only [Set.mem_diff, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hv'
        obtain ⟨i, hi⟩ := hv'.2
        exact Set.mem_iUnion.mpr ⟨i, hv'.1 i, hi⟩
      · refine measure_iUnion_null fun i => ?_
        have hset : {v : Fin h → V | v i ∈ W i \ Y i} =
            Set.univ.pi (fun j => if j = i then W i \ Y i else Set.univ) := by
          ext v; simp [Set.mem_pi]
        rw [hset, Measure.pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hdiff0 i])
    have hsplitR : Set.univ.pi W ∩ R = (Set.univ.pi Y ∩ R) ∪ ((Set.univ.pi W \ Set.univ.pi Y) ∩ R) := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff]
      constructor
      · intro ⟨hw, hr⟩
        by_cases hy : v ∈ Set.univ.pi Y
        · exact Or.inl ⟨hy, hr⟩
        · exact Or.inr ⟨⟨hw, hy⟩, hr⟩
      · rintro (⟨hy, hr⟩ | ⟨⟨hw, _⟩, hr⟩)
        · exact ⟨fun i _ => hYW i (hy i (Set.mem_univ i)), hr⟩
        · exact ⟨hw, hr⟩
    have hnu_eq : nuSet μ R Y = nuSet μ R W := by
      unfold nuSet
      congr 1
      rw [hsplitR]
      have hle1 : (Measure.pi (fun _ : Fin h => μ)) (Set.univ.pi Y ∩ R) ≤
          (Measure.pi (fun _ : Fin h => μ)) ((Set.univ.pi Y ∩ R) ∪ ((Set.univ.pi W \ Set.univ.pi Y) ∩ R)) :=
        measure_mono Set.subset_union_left
      have hle2 : (Measure.pi (fun _ : Fin h => μ)) ((Set.univ.pi Y ∩ R) ∪ ((Set.univ.pi W \ Set.univ.pi Y) ∩ R)) ≤
          (Measure.pi (fun _ : Fin h => μ)) (Set.univ.pi Y ∩ R) := by
        calc (Measure.pi (fun _ : Fin h => μ)) ((Set.univ.pi Y ∩ R) ∪ ((Set.univ.pi W \ Set.univ.pi Y) ∩ R))
            ≤ (Measure.pi (fun _ : Fin h => μ)) (Set.univ.pi Y ∩ R) +
              (Measure.pi (fun _ : Fin h => μ)) ((Set.univ.pi W \ Set.univ.pi Y) ∩ R) := measure_union_le _ _
          _ = (Measure.pi (fun _ : Fin h => μ)) (Set.univ.pi Y ∩ R) := by rw [hae, add_zero]
      exact le_antisymm hle1 hle2
    have hdens_eq : densSet μ R Y = densSet μ R W := by
      unfold densSet; rw [hnu_eq, hYeqW]
    linarith
  push_neg at hγ1
  have hgt1 : 1 < 1 + γ / 2 := by linarith
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (mul_pos (by norm_num : (0 : ℝ) < 4) hδ)
    (inv_lt_one_of_one_lt₀ hgt1)
  have hk₀' : 1 < (4 * δ) * (1 + γ / 2) ^ k₀ := by
    rw [inv_pow, ← one_div] at hk₀
    have hpos : 0 < (1 + γ / 2) ^ k₀ := by positivity
    exact (div_lt_iff₀ hpos).mp hk₀
  let β : ℝ := δ * γ / (2 : ℝ) ^ h
  have hβ_pos : 0 < β := by positivity
  have hβ_le1 : β ≤ 1 := by
    have h2h : (1 : ℝ) ≤ (2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
    dsimp [β]
    rw [div_le_one (by positivity)]
    nlinarith
  let α : ℝ := (1 / (h : ℝ) ^ h) * β ^ k₀
  have hα_pos : 0 < α := by positivity
  refine ⟨α, hα_pos, fun V _ μ _ _ hμpos R hR hdens => ?_⟩
  obtain ⟨W₀, hW₀m, hW₀d, _, hW₀v, hW₀dens⟩ := lemma_6_2_set μ h hh hμpos R hR
  have hW₀prod : prodMeas μ W₀ = (1 / (h : ℝ) ^ h) * (μ Set.univ).toReal ^ h := by
    unfold prodMeas
    simp only [hW₀v, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
    ring
  have hloop : ∀ k : ℕ, k ≤ k₀ →
      ∀ W : Fin h → Set V,
        (∀ i, MeasurableSet (W i)) →
        Pairwise (Function.onFun Disjoint W) →
        prodMeas μ W ≥ (1 / (h : ℝ) ^ h) * β ^ (k₀ - k) * (μ Set.univ).toReal ^ h →
        densSet μ R W ≥ (4 * δ) * (1 + γ / 2) ^ (k₀ - k) →
        ∃ X : Fin h → Set V,
          (∀ i, MeasurableSet (X i)) ∧
          Pairwise (Function.onFun Disjoint X) ∧
          IsSuperregularSet μ R X γ δ ∧
          prodMeas μ X ≥ α * (μ Set.univ).toReal ^ h := by
    intro k
    induction k with
    | zero =>
      intro _ W _ _ _ hWd
      simp only [Nat.sub_zero] at hWd
      have hle1 := densSet_le_one μ R W
      linarith
    | succ k ih =>
      intro hk W hWm hWd hWprod hWdens
      by_cases hsup : IsSuperregularSet μ R W γ δ
      · refine ⟨W, hWm, hWd, hsup, ?_⟩
        have hpow_le : β ^ k₀ ≤ β ^ (k₀ - (k + 1)) :=
          pow_le_pow_of_le_one hβ_pos.le hβ_le1 (Nat.sub_le k₀ (k + 1))
        calc prodMeas μ W ≥ (1 / (h : ℝ) ^ h) * β ^ (k₀ - (k + 1)) * (μ Set.univ).toReal ^ h := hWprod
          _ ≥ (1 / (h : ℝ) ^ h) * β ^ k₀ * (μ Set.univ).toReal ^ h := by
              have h1 : 0 ≤ (1 / (h : ℝ) ^ h) := by positivity
              have h2 : 0 ≤ (μ Set.univ).toReal ^ h := pow_nonneg hμpos.le h
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le h1) h2
          _ = α * (μ Set.univ).toReal ^ h := rfl
      · have hWpos : 0 < prodMeas μ W := by
          have h1 : 0 < (1 / (h : ℝ) ^ h) * β ^ (k₀ - (k + 1)) * (μ Set.univ).toReal ^ h := by positivity
          linarith
        have h4le : 4 * δ ≤ densSet μ R W := by
          have h1le : 1 ≤ (1 + γ / 2) ^ (k₀ - (k + 1)) := one_le_pow₀ (by linarith)
          nlinarith
        obtain ⟨Z, hZm, hZW, hZprod, hZdens⟩ :=
          lemma_6_3_corrected_set μ R hR W hWm hWpos hγ hγ1 hδ h4le hsup
        have hZd : Pairwise (Function.onFun Disjoint Z) := fun i j hij =>
          Disjoint.mono (hZW i) (hZW j) (hWd hij)
        have hsub_eq : k₀ - k = (k₀ - (k + 1)) + 1 := by omega
        refine ih (by omega) Z hZm hZd ?_ ?_
        · rw [hsub_eq, pow_succ]
          have hmul : β * ((1 / (h : ℝ) ^ h) * β ^ (k₀ - (k + 1)) * (μ Set.univ).toReal ^ h) ≤
              β * prodMeas μ W := mul_le_mul_of_nonneg_left hWprod hβ_pos.le
          linarith
        · rw [hsub_eq, pow_succ]
          have hmul : (4 * δ) * (1 + γ / 2) ^ (k₀ - (k + 1)) * (1 + γ / 2) ≤
              densSet μ R W * (1 + γ / 2) := mul_le_mul_of_nonneg_right hWdens (by linarith)
          linarith
  refine hloop k₀ (le_refl k₀) W₀ hW₀m hW₀d ?_ ?_
  · simp [hW₀prod]
  · simp; linarith

/-! Part C: Proofs of claim_18 (Lemma 6.2) and claim_19 (Lemma 6.4) -/

theorem prove_claim_18 : claim_18 := by
  intro V _ μ _ _ h hh hμpos E _ hEm
  obtain ⟨P, hPm, hPd, hPu, hPv, hPdens⟩ :=
    lemma_6_2_set μ h hh hμpos {v : Fin h → V | Finset.univ.image v ∈ E} hEm
  refine ⟨P, hPm, hPd, hPu, hPv, ?_⟩
  rw [← densSet_eq_edgeDensity]
  exact hPdens

theorem prove_claim_19 : claim_19 := by
  intro γ δ hγ hδ h hh
  obtain ⟨α, hα, hres⟩ := lemma_6_4_set_clean γ δ hγ hδ h hh
  refine ⟨α, hα, fun V _ μ _ _ hμpos E _ hEm hdens => ?_⟩
  obtain ⟨X, hXm, hXd, hXsup, hXprod⟩ :=
    hres V μ hμpos {v : Fin h → V | Finset.univ.image v ∈ E} hEm hdens
  exact ⟨X, hXm, hXd, (isSuperregularSet_iff μ E X γ δ).mp hXsup, hXprod⟩

/-! Part D: Proofs of claim_20 (Lemma 6.5), claim_21 (Corollary 6.6), claim_17 (Theorem 6.1) -/

lemma ordered_mem_completePartite_iff {V : Type} {h : ℕ} (A : Fin h → Set V)
    (hAd : Pairwise (Function.onFun Disjoint A)) (v : Fin h → V) :
    Finset.univ.image v ∈ completePartiteEdges A ↔
      ∃ σ : Equiv.Perm (Fin h), ∀ i : Fin h, v i ∈ A (σ i) := by
  constructor
  · rintro ⟨w, hw, heq⟩
    have hwinj : Function.Injective w := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.mp (hAd hne) (hw i) (hij ▸ hw j)
    have hcard_eq : (Finset.univ.image v).card = h := by
      rw [← heq, Finset.card_image_of_injective _ hwinj, Finset.card_fin]
    have hvinj : Function.Injective v := by
      have hcard_eq' : (Finset.univ.image v).card = (Finset.univ : Finset (Fin h)).card := by
        rw [hcard_eq, Finset.card_fin]
      intro i₁ i₂ h12
      exact Finset.card_image_iff.mp hcard_eq'
        (Finset.mem_coe.mpr (Finset.mem_univ i₁)) (Finset.mem_coe.mpr (Finset.mem_univ i₂)) h12
    have hex : ∀ i : Fin h, ∃ j : Fin h, v i = w j := by
      intro i
      have hmem : v i ∈ Finset.univ.image w := heq ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      exact ⟨j, hj.symm⟩
    choose σ hσ using hex
    have hσinj : Function.Injective σ := by
      intro i₁ i₂ h12
      exact hvinj (by rw [hσ i₁, hσ i₂, h12])
    refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσinj), fun i => ?_⟩
    change v i ∈ A (σ i)
    rw [hσ i]
    exact hw (σ i)
  · rintro ⟨σ, hσ⟩
    refine ⟨fun j => v (σ.symm j), fun j => ?_, ?_⟩
    · simpa using hσ (σ.symm j)
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨σ.symm j, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨σ i, by simp⟩

lemma measurableSet_unionPartiteEdges {V : Type} [MeasurableSpace V] {m h : ℕ}
    (C : Fin m → Fin h → Set V)
    (hCm : ∀ t i, MeasurableSet (C t i))
    (hCd : ∀ t, Pairwise (Function.onFun Disjoint (C t))) :
    MeasurableSet {v : Fin h → V | Finset.univ.image v ∈ unionPartiteEdges C} := by
  have heq : {v : Fin h → V | Finset.univ.image v ∈ unionPartiteEdges C} =
      ⋃ t : Fin m, ⋃ σ : Equiv.Perm (Fin h), Set.univ.pi (fun i => C t (σ i)) := by
    ext v
    simp only [Set.mem_ofPred_eq, unionPartiteEdges, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨σ, hσ⟩ := (ordered_mem_completePartite_iff (C t) (hCd t) v).mp ht
      exact ⟨t, σ, hσ⟩
    · rintro ⟨t, σ, hσ⟩
      exact ⟨t, (ordered_mem_completePartite_iff (C t) (hCd t) v).mpr ⟨σ, hσ⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun σ =>
    MeasurableSet.univ_pi fun i => hCm t (σ i)

theorem prove_claim_20 : claim_20 := by
  intro c ε hc hε h hh
  by_cases hε1 : 1 ≤ ε
  · refine ⟨0, fun V _ μ _ _ hμpos E _ _ => ⟨0, Fin.elim0, le_refl 0, fun t => Fin.elim0 t,
      fun t => Fin.elim0 t, ?_⟩⟩
    have hnonneg : 0 ≤ hypergraphDensity μ h (unionPartiteEdges (Fin.elim0 : Fin 0 → Fin h → Set V)) :=
      div_nonneg ENNReal.toReal_nonneg (pow_nonneg hμpos.le h)
    linarith
  push_neg at hε1
  by_cases hc1 : 1 < c
  · refine ⟨0, fun V _ μ _ _ hμpos E _ hstruct => ?_⟩
    obtain ⟨S, hSm, hSd, _, hSv⟩ := exists_equipartition_measure μ MeasurableSet.univ hh
    obtain ⟨Y, _, hYS, hYc, _⟩ := hstruct S hSm hSd
    have h0pos : 0 < (μ (S ⟨0, by omega⟩)).toReal := by
      rw [hSv]; exact div_pos hμpos (Nat.cast_pos.mpr (by omega))
    have hle : (μ (Y ⟨0, by omega⟩)).toReal ≤ (μ (S ⟨0, by omega⟩)).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hYS _))
    have := hYc ⟨0, by omega⟩
    nlinarith
  push_neg at hc1
  let δ : ℝ := ε / 8
  let γ : ℝ := c ^ h
  have hδ : 0 < δ := by positivity
  have hγ : 0 < γ := pow_pos hc h
  obtain ⟨α, hα, h64⟩ := lemma_6_4_set_clean γ δ hγ hδ h hh
  let β : ℝ := δ * γ * α
  have hβ : 0 < β := by positivity
  let L : ℕ := Nat.ceil β⁻¹
  refine ⟨L, fun V _ μ _ _ hμpos E _ hstruct => ?_⟩
  have hμh_pos : 0 < (μ Set.univ).toReal ^ h := pow_pos hμpos h
  have hloop : ∀ k : ℕ, k ≤ L →
      ∀ (m : ℕ) (C : Fin m → Fin h → Set V),
        m = L - k →
        (∀ t i, MeasurableSet (C t i)) →
        (∀ t, IsHomogeneousHyp E (C t)) →
        hypergraphDensity μ h (unionPartiteEdges C) ≥ (m : ℝ) * β →
        ∃ (m' : ℕ) (C' : Fin m' → Fin h → Set V),
          m' ≤ L ∧
          (∀ t i, MeasurableSet (C' t i)) ∧
          (∀ t, IsHomogeneousHyp E (C' t)) ∧
          hypergraphDensity μ h (unionPartiteEdges C') ≥ 1 - ε := by
    intro k
    induction k with
    | zero =>
      intro _ m C hm hCm hChom hdens
      refine ⟨m, C, by omega, hCm, hChom, ?_⟩
      have hmL : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : L ≤ m)
      have h1 : 1 ≤ (L : ℝ) * β := by
        have := (inv_le_iff_one_le_mul₀ hβ).mp (Nat.le_ceil β⁻¹)
        linarith
      have h2 : 1 ≤ (m : ℝ) * β := by nlinarith
      linarith
    | succ k ih =>
      intro hk m C hm hCm hChom hdens
      by_cases hdone : hypergraphDensity μ h (unionPartiteEdges C) ≥ 1 - ε
      · exact ⟨m, C, by omega, hCm, hChom, hdone⟩
      push_neg at hdone
      let Cov : Set (Fin h → V) := {v : Fin h → V | Finset.univ.image v ∈ unionPartiteEdges C}
      have hCov_m : MeasurableSet Cov := measurableSet_unionPartiteEdges C hCm (fun t => (hChom t).1)
      let R : Set (Fin h → V) := Covᶜ
      have hR_m : MeasurableSet R := hCov_m.compl
      have hpi_univ : ((Measure.pi (fun _ : Fin h => μ)) (Set.univ : Set (Fin h → V))).toReal =
          (μ Set.univ).toReal ^ h := by
        have h1 : (Set.univ : Set (Fin h → V)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
        rw [h1, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hR_meas : ((Measure.pi (fun _ : Fin h => μ)) R).toReal =
          (μ Set.univ).toReal ^ h - hypergraphMeas μ h (unionPartiteEdges C) := by
        have hdiff : R = Set.univ \ Cov := (Set.compl_eq_univ_diff Cov)
        rw [hdiff, measure_diff (Set.subset_univ Cov) hCov_m.nullMeasurableSet (measure_ne_top _ _),
          ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ Cov)) (measure_ne_top _ _), hpi_univ]
        rfl
      have hR_dens : ((Measure.pi (fun _ : Fin h => μ)) R).toReal / ((μ Set.univ).toReal ^ h) ≥ 8 * δ := by
        have hcov_lt : hypergraphMeas μ h (unionPartiteEdges C) < (1 - ε) * (μ Set.univ).toReal ^ h :=
          (div_lt_iff₀ hμh_pos).mp hdone
        rw [ge_iff_le, le_div_iff₀ hμh_pos, hR_meas]
        dsimp [δ]
        linarith
      obtain ⟨X, hXm, hXd, hXsup, hXprod⟩ := h64 V μ hμpos R hR_m hR_dens
      obtain ⟨A, hAm, hAX, hAc, hAhom⟩ := hstruct X hXm hXd
      have hAprod : prodMeas μ A ≥ γ * prodMeas μ X := by
        unfold prodMeas
        calc ∏ i : Fin h, (μ (A i)).toReal
            ≥ ∏ i : Fin h, (c * (μ (X i)).toReal) := by
              gcongr with i _
              exact hAc i
          _ = γ * ∏ i : Fin h, (μ (X i)).toReal := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hAdens := hXsup A hAm hAX hAprod
      have hAprod_pos : 0 < prodMeas μ A := by
        have hXpos : 0 < prodMeas μ X := by
          have : 0 < α * (μ Set.univ).toReal ^ h := by positivity
          linarith
        nlinarith
      have hAnu : nuSet μ R A ≥ β * (μ Set.univ).toReal ^ h := by
        have h1 : δ * prodMeas μ A ≤ nuSet μ R A := by
          unfold densSet at hAdens; exact (le_div_iff₀ hAprod_pos).mp hAdens
        have h2 : γ * (α * (μ Set.univ).toReal ^ h) ≤ prodMeas μ A := by nlinarith
        dsimp [β]
        nlinarith
      let C' : Fin (m + 1) → Fin h → Set V := Fin.snoc C A
      have hC'm : ∀ t i, MeasurableSet (C' t i) := fun t i => by
        refine Fin.lastCases ?_ (fun j => ?_) t
        · simpa [C'] using hAm i
        · simpa [C'] using hCm j i
      have hC'hom : ∀ t, IsHomogeneousHyp E (C' t) := fun t => by
        refine Fin.lastCases ?_ (fun j => ?_) t
        · simpa [C'] using hAhom
        · simpa [C'] using hChom j
      have hnew_cov : hypergraphMeas μ h (unionPartiteEdges C') ≥
          hypergraphMeas μ h (unionPartiteEdges C) + nuSet μ R A := by
        let Cov' : Set (Fin h → V) := {v : Fin h → V | Finset.univ.image v ∈ unionPartiteEdges C'}
        have hsub : Cov ∪ (Set.univ.pi A ∩ R) ⊆ Cov' := by
          rintro v (hv | ⟨hvA, _⟩)
          · simp only [Cov, Cov', Set.mem_ofPred_eq, unionPartiteEdges, Set.mem_iUnion] at hv ⊢
            obtain ⟨t, ht⟩ := hv
            refine ⟨t.castSucc, ?_⟩
            simpa [C'] using ht
          · simp only [Cov', Set.mem_ofPred_eq, unionPartiteEdges, Set.mem_iUnion]
            refine ⟨Fin.last m, ?_⟩
            have hlast : C' (Fin.last m) = A := by simp [C']
            rw [hlast]
            exact ⟨v, fun i => hvA i (Set.mem_univ i), rfl⟩
        have hdisj : Disjoint Cov (Set.univ.pi A ∩ R) := by
          rw [Set.disjoint_left]
          intro v hvc hvr
          exact hvr.2 hvc
        have hmono := measure_mono (μ := Measure.pi (fun _ : Fin h => μ)) hsub
        rw [measure_union hdisj ((MeasurableSet.univ_pi hAm).inter hR_m)] at hmono
        have hR := ENNReal.toReal_mono (measure_ne_top _ _) hmono
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hR
        exact hR
      have hC'dens : hypergraphDensity μ h (unionPartiteEdges C') ≥ ((m + 1 : ℕ) : ℝ) * β := by
        unfold hypergraphDensity at hdens ⊢
        rw [ge_iff_le, le_div_iff₀ hμh_pos] at hdens ⊢
        push_cast
        linarith [hnew_cov, hAnu]
      exact ih (by omega) (m + 1) C' (by omega) hC'm hC'hom hC'dens
  exact hloop L (le_refl L) 0 Fin.elim0 (by omega) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
    (by
      rw [Nat.cast_zero, zero_mul]
      unfold hypergraphDensity
      exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg hμpos.le h))

theorem prove_claim_21 : claim_21 := by
  intro c ε hc hε h hh
  obtain ⟨L, hL⟩ := prove_claim_20 c ε hc hε h hh
  refine ⟨(h + 1) ^ L, fun V _ μ _ _ hμpos E hEcard hstruct => ?_⟩
  obtain ⟨m, C, hmL, hCm, hChom, hCdens⟩ := hL V μ hμpos E hEcard hstruct
  let sig : V → (Fin m → Option (Fin h)) := fun v t =>
    if hex : ∃ i : Fin h, v ∈ C t i then some (Classical.choose hex) else none
  have hsig_some : ∀ v t i, v ∈ C t i → sig v t = some i := by
    intro v t i hvi
    have hex : ∃ j : Fin h, v ∈ C t j := ⟨i, hvi⟩
    dsimp [sig]
    rw [dif_pos hex]
    congr 1
    have hch := Classical.choose_spec hex
    by_contra hne
    exact Set.disjoint_left.mp ((hChom t).1 hne) hch hvi
  let S : Type := Fin m → Option (Fin h)
  have hScard : Fintype.card S = (h + 1) ^ m := by
    simp [S, Fintype.card_option]
  let eS : Fin ((h + 1) ^ m) ≃ S := (Fintype.equivFinOfCardEq hScard).symm
  let P : Fin ((h + 1) ^ m) → Set V := fun k => sig ⁻¹' {eS k}
  have hPm : ∀ k, MeasurableSet (P k) := by
    intro k
    have hcell : P k = ⋂ t : Fin m,
        match eS k t with
        | some i => C t i
        | none => (⋃ i : Fin h, C t i)ᶜ := by
      ext v
      simp only [P, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
      constructor
      · intro hv t
        have hvt : sig v t = eS k t := congrFun hv t
        cases hval : eS k t with
        | none =>
          simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
          intro i hvi
          have := hsig_some v t i hvi
          rw [hvt, hval] at this
          cases this
        | some i =>
          dsimp [sig] at hvt
          by_cases hex : ∃ j, v ∈ C t j
          · rw [dif_pos hex, hval] at hvt
            have heqi : Classical.choose hex = i := Option.some.inj hvt
            rw [← heqi]
            exact Classical.choose_spec hex
          · rw [dif_neg hex, hval] at hvt
            cases hvt
      · intro hall
        funext t
        have ht := hall t
        cases hval : eS k t with
        | none =>
          rw [hval] at ht
          simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at ht
          dsimp [sig]
          rw [dif_neg (by push_neg; exact ht)]
        | some i =>
          rw [hval] at ht
          exact hsig_some v t i ht
    rw [hcell]
    refine MeasurableSet.iInter fun t => ?_
    cases eS k t with
    | none => exact (MeasurableSet.iUnion fun i => hCm t i).compl
    | some i => exact hCm t i
  have hPd : Pairwise (Function.onFun Disjoint P) := by
    intro k₁ k₂ hne
    dsimp only [Function.onFun, P]
    rw [Set.disjoint_left]
    intro v h1 h2
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
    exact hne (eS.injective (h1.symm.trans h2))
  have hPu : (⋃ k, P k) = Set.univ := by
    ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, P, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨eS.symm (sig v), by simp⟩
  have hsub : unionPartiteEdges C ⊆ homHypergraph h E P := by
    intro e he
    simp only [unionPartiteEdges, Set.mem_iUnion, completePartiteEdges, Set.mem_ofPred_eq] at he
    obtain ⟨t, v, hv, rfl⟩ := he
    let idx : Fin h → Fin ((h + 1) ^ m) := fun r => eS.symm (sig (v r))
    have hsub_r : ∀ r : Fin h, P (idx r) ⊆ C t r := by
      intro r x hx
      simp only [P, idx, Set.mem_preimage, Set.mem_singleton_iff, Equiv.apply_symm_apply] at hx
      have hxt : sig x t = sig (v r) t := congrFun hx t
      rw [hsig_some (v r) t r (hv r)] at hxt
      dsimp [sig] at hxt
      by_cases hex : ∃ j, x ∈ C t j
      · rw [dif_pos hex] at hxt
        rw [← Option.some.inj hxt]
        exact Classical.choose_spec hex
      · rw [dif_neg hex] at hxt
        cases hxt
    have hidx_hom : IsHomogeneousHyp E (fun r => P (idx r)) := by
      refine ⟨fun r₁ r₂ hne => Disjoint.mono (hsub_r r₁) (hsub_r r₂) ((hChom t).1 hne), ?_⟩
      rcases (hChom t).2 with hall | hnone
      · exact Or.inl fun w hw => hall w fun r => hsub_r r (hw r)
      · exact Or.inr fun w hw => hnone w fun r => hsub_r r (hw r)
    exact ⟨idx, hidx_hom, v, fun r => by simp [P, idx], rfl⟩
  have hmeas_le : hypergraphMeas μ h (unionPartiteEdges C) ≤ hypergraphMeas μ h (homHypergraph h E P) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun v hv => hsub hv)
  refine ⟨(h + 1) ^ m, P, Nat.pow_le_pow_right (by omega) hmL, hPm, hPd, hPu, ?_⟩
  have hdens_le : hypergraphDensity μ h (unionPartiteEdges C) ≤ hypergraphDensity μ h (homHypergraph h E P) :=
    div_le_div_of_nonneg_right hmeas_le (pow_nonneg hμpos.le h)
  linarith

lemma measurableSet_homHypergraph {V : Type} [MeasurableSpace V] {m : ℕ} (h : ℕ)
    (E : Set (Finset V)) (P : Fin m → Set V) (hPm : ∀ i, MeasurableSet (P i)) :
    MeasurableSet {v : Fin h → V | Finset.univ.image v ∈ homHypergraph h E P} := by
  have heq : {v : Fin h → V | Finset.univ.image v ∈ homHypergraph h E P} =
      ⋃ (idx : Fin h → Fin m) (_ : IsHomogeneousHyp E (fun r => P (idx r))),
        ⋃ σ : Equiv.Perm (Fin h), Set.univ.pi (fun r => P (idx (σ r))) := by
    ext v
    simp only [Set.mem_ofPred_eq, homHypergraph, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨idx, hhom, w, hw, heq⟩
      obtain ⟨σ, hσ⟩ := (ordered_mem_completePartite_iff (fun r => P (idx r)) hhom.1 v).mp ⟨w, hw, heq⟩
      exact ⟨idx, hhom, σ, hσ⟩
    · rintro ⟨idx, hhom, σ, hσ⟩
      obtain ⟨w, hw, heq⟩ := (ordered_mem_completePartite_iff (fun r => P (idx r)) hhom.1 v).mpr ⟨σ, hσ⟩
      exact ⟨idx, hhom, w, hw, heq⟩
  rw [heq]
  exact MeasurableSet.iUnion fun idx => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun σ => MeasurableSet.univ_pi fun r => hPm (idx (σ r))

set_option maxHeartbeats 800000 in
theorem prove_claim_17 : claim_17 := by
  intro c ε hc hε h hh
  obtain ⟨M, hM⟩ := prove_claim_21 c (ε / 2) hc (by linarith) h hh
  let K : ℕ := max (max h (Nat.ceil ε⁻¹)) (Nat.ceil (2 * (M : ℝ) * (h : ℝ) / ε))
  refine ⟨K, le_trans (le_max_left _ _) (le_max_left _ _), fun V _ μ _ _ E hEcard hstruct k hk => ?_⟩
  have hk_ge_h : h ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk_ge_1 : 1 ≤ k := le_trans hh hk_ge_h
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hμ0 : (μ Set.univ).toReal = 0
  · let P : Fin k → Set V := fun i => if i.1 = 0 then Set.univ else ∅
    have hPm : ∀ i, MeasurableSet (P i) := fun i => by
      dsimp [P]; split_ifs <;> [exact MeasurableSet.univ; exact MeasurableSet.empty]
    have hPd : Pairwise (Function.onFun Disjoint P) := by
      intro i j hij
      dsimp only [Function.onFun, P]
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · exact absurd (Fin.ext (hi.trans hj.symm)) hij
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    have hPu : (⋃ i, P i) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨⟨0, by omega⟩, by simp [P]⟩
    have hPv : ∀ i, (μ (P i)).toReal = (μ Set.univ).toReal / (k : ℝ) := by
      intro i; rw [hμ0, zero_div]
      dsimp [P]; split_ifs <;> [exact hμ0; simp]
    refine ⟨P, hPm, hPd, hPu, hPv, ?_⟩
    by_cases hh1 : h = 1
    · subst hh1
      have hsub : ((Finset.univ : Finset (Fin k)).powersetCard 1).filter
          (fun I => ¬ IsHomogeneousHypSub E P I) ⊆ {{⟨0, by omega⟩}} := by
        intro I hI
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
        rw [Finset.mem_singleton]
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hI.1.2
        congr 1
        by_contra ha0
        apply hI.2
        refine Or.inl fun v hv => ?_
        have hmem := hv ⟨a, by simp⟩
        have ha1 : a.1 ≠ 0 := fun h0 => ha0 (Fin.ext h0)
        simp [P, ha1] at hmem
      have hcard : (((Finset.univ : Finset (Fin k)).powersetCard 1).filter
          (fun I => ¬ IsHomogeneousHypSub E P I)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have h1le : (1 : ℝ) ≤ ε * (k : ℝ) := by
        have hkε : ε⁻¹ ≤ (k : ℝ) :=
          le_trans (Nat.le_ceil ε⁻¹)
            (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk)
        rwa [inv_le_iff_one_le_mul₀ hε, mul_comm] at hkε
      simpa [Nat.choose_one_right] using le_trans (by exact_mod_cast hcard) h1le
    · have hh2 : 2 ≤ h := by omega
      have hempty : ((Finset.univ : Finset (Fin k)).powersetCard h).filter
          (fun I => ¬ IsHomogeneousHypSub E P I) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro I hI
        push_neg
        rw [Finset.mem_powersetCard] at hI
        have hex : ∃ a ∈ I, a.1 ≠ 0 := by
          by_contra hall; push_neg at hall
          have hsub : I ⊆ {⟨0, by omega⟩} := fun a ha => Finset.mem_singleton.mpr (Fin.ext (hall a ha))
          have := Finset.card_le_card hsub
          simp at this; omega
        obtain ⟨a, haI, ha0⟩ := hex
        refine Or.inl fun v hv => ?_
        have hmem := hv ⟨a, haI⟩
        simp [P, ha0] at hmem
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hε.le (Nat.cast_nonneg _)
  have hμpos : 0 < (μ Set.univ).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
  obtain ⟨m, Q, hmM, hQm, hQd, hQu, hQdens⟩ := hM V μ hμpos E hEcard hstruct
  set unit := (μ Set.univ).toReal / (k : ℝ)
  have hunit_pos : 0 < unit := div_pos hμpos hk_pos
  -- For each i : Fin m, split Q i into q i := ⌊(μ (Q i)).toReal / unit⌋ pieces of measure unit + 1 remainder
  let q : Fin m → ℕ := fun i => Nat.floor ((μ (Q i)).toReal / unit)
  have hpart_i : ∀ i : Fin m,
      ∃ (B : Fin (q i) → Set V) (rem : Set V),
        (∀ j, MeasurableSet (B j)) ∧ MeasurableSet rem ∧
        Pairwise (Function.onFun Disjoint B) ∧
        (∀ j, Disjoint (B j) rem) ∧
        (⋃ j, B j) ∪ rem = Q i ∧
        (∀ j, (μ (B j)).toReal = unit) ∧
        (μ rem).toReal < unit := by
    intro i
    let w : Fin (q i + 1) → ℝ := Fin.snoc (fun _ => unit) ((μ (Q i)).toReal - (q i : ℝ) * unit)
    have hqle : (q i : ℝ) * unit ≤ (μ (Q i)).toReal :=
      (le_div_iff₀ hunit_pos).mp (Nat.floor_le (div_nonneg ENNReal.toReal_nonneg hunit_pos.le))
    have hqlt : (μ (Q i)).toReal < ((q i : ℝ) + 1) * unit :=
      (div_lt_iff₀ hunit_pos).mp (Nat.lt_floor_add_one _)
    have hw_nn : ∀ r : Fin (q i + 1), 0 ≤ w r := fun r => by
      refine Fin.lastCases ?_ (fun j => ?_) r
      · simp only [w, Fin.snoc_last]; linarith
      · simp only [w, Fin.snoc_castSucc]; exact hunit_pos.le
    have hw_sum : ∑ r : Fin (q i + 1), w r = (μ (Q i)).toReal := by
      rw [Fin.sum_univ_castSucc]
      simp only [w, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    obtain ⟨U, hUm, hUd, hUu, hUv⟩ := exists_partition_measures_pos μ (q i) (Q i) (hQm i) w hw_nn hw_sum
    refine ⟨fun j => U j.castSucc, U (Fin.last (q i)),
      fun j => hUm j.castSucc, hUm (Fin.last (q i)),
      fun j₁ j₂ hne => hUd (fun h' => hne (Fin.castSucc_injective _ h')),
      fun j => hUd (Fin.castSucc_ne_last j), ?_, ?_, ?_⟩
    · rw [← hUu]
      ext x; simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨j, hj⟩ | hl)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last (q i), hl⟩
      · rintro ⟨r, hr⟩
        exact Fin.lastCases (fun hr' => Or.inr hr') (fun j hj => Or.inl ⟨j, hj⟩) r hr
    · intro j; simpa [w] using hUv j.castSucc
    · rw [hUv (Fin.last (q i))]; simp only [w, Fin.snoc_last]; linarith
  choose B rem hBm hremm hBd hBremd hBu hBv hremv using hpart_i
  -- Total measure of union of all B i j + union of rem i equals μ Set.univ = k * unit
  let W : Set V := ⋃ i : Fin m, rem i
  have hWm : MeasurableSet W := MeasurableSet.iUnion hremm
  have hWdisj_rem : Pairwise (Function.onFun Disjoint rem) := fun i₁ i₂ hne =>
    Disjoint.mono (hBu i₁ ▸ Set.subset_union_right) (hBu i₂ ▸ Set.subset_union_right) (hQd hne)
  have hW_meas : (μ W).toReal = ∑ i : Fin m, (μ (rem i)).toReal := by
    dsimp [W]
    rw [measure_iUnion hWdisj_rem hremm, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  have hQi_sum : ∑ i : Fin m, (μ (Q i)).toReal = (μ Set.univ).toReal := by
    rw [← hQu, measure_iUnion hQd hQm, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  have hQi_split : ∀ i : Fin m, (μ (Q i)).toReal = (q i : ℝ) * unit + (μ (rem i)).toReal := by
    intro i
    have hdisj : Disjoint (⋃ j, B i j) (rem i) := by
      rw [Set.disjoint_iUnion_left]; exact hBremd i
    rw [← hBu i, measure_union hdisj (hremm i), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_iUnion (hBd i) (hBm i), tsum_fintype, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    simp [hBv i]
  let totalB : ℕ := ∑ i : Fin m, q i
  have hsum_eq : (totalB : ℝ) * unit + (μ W).toReal = (k : ℝ) * unit := by
    have h1 : (μ Set.univ).toReal = (k : ℝ) * unit := by dsimp [unit]; field_simp [hk_pos.ne']
    rw [← h1, ← hQi_sum, hW_meas]
    simp_rw [hQi_split]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast [totalB]
    rfl
  have htotalB_le : totalB ≤ k := by
    have hWnn : 0 ≤ (μ W).toReal := ENNReal.toReal_nonneg
    have hle : (totalB : ℝ) * unit ≤ (k : ℝ) * unit := by linarith
    have hle' : (totalB : ℝ) ≤ (k : ℝ) := le_of_mul_le_mul_right hle hunit_pos
    exact_mod_cast hle'
  let remCount : ℕ := k - totalB
  have hW_val : (μ W).toReal = (remCount : ℝ) * unit := by
    have hsub : (remCount : ℝ) = (k : ℝ) - (totalB : ℝ) := Nat.cast_sub htotalB_le
    rw [hsub]; linarith
  have hW_le_m : (μ W).toReal ≤ (m : ℝ) * unit := by
    rw [hW_meas]
    calc ∑ i : Fin m, (μ (rem i)).toReal ≤ ∑ _ : Fin m, unit :=
          Finset.sum_le_sum fun i _ => le_of_lt (hremv i)
      _ = (m : ℝ) * unit := by simp
  -- Partition W into remCount pieces of measure unit (if remCount = 0 then W has measure 0, merge into first piece!)
  -- Even cleaner: build Fin k indexed parts directly via Σ i : Fin m, Fin (q i) plus Fin remCount!
  have hW_part : ∃ Wp : Fin remCount → Set V,
      (∀ j, MeasurableSet (Wp j)) ∧
      Pairwise (Function.onFun Disjoint Wp) ∧
      (remCount = 0 → W = ∅ ∨ (μ W).toReal = 0) ∧
      (0 < remCount → (⋃ j, Wp j) = W) ∧
      (∀ j, (μ (Wp j)).toReal = unit) := by
    by_cases hr0 : remCount = 0
    · refine ⟨fun j => Fin.elim0 (j.cast hr0), fun j => Fin.elim0 (j.cast hr0),
        fun j => Fin.elim0 (j.cast hr0),
        fun _ => Or.inr (by rw [hW_val, hr0]; simp), fun h => by omega,
        fun j => Fin.elim0 (j.cast hr0)⟩
    · obtain ⟨Wp, hWpm, hWpd, hWpu, hWpv⟩ :=
        exists_equipartition_measure μ hWm (by omega : 1 ≤ remCount)
      refine ⟨Wp, hWpm, hWpd, fun h => absurd h hr0, fun _ => hWpu, fun j => ?_⟩
      rw [hWpv j, hW_val]
      have hne : (remCount : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
      field_simp
  obtain ⟨Wp, hWpm, hWpd, _, hWpu, hWpv⟩ := hW_part
  -- Combine B (size totalB) and Wp (size remCount) into a Fin k partition; if remCount = 0, absorb W into index 0!
  let idxSum := (Σ i : Fin m, Fin (q i)) ⊕ Fin remCount
  have hcard_idx : Fintype.card idxSum = k := by
    simp only [idxSum, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    change totalB + remCount = k
    omega
  let eIdx : Fin k ≃ idxSum := (Fintype.equivFinOfCardEq hcard_idx).symm
  let rawP : Fin k → Set V := fun r =>
    match eIdx r with
    | Sum.inl ⟨i, j⟩ => B i j
    | Sum.inr j => Wp j
  let P : Fin k → Set V := fun r =>
    if remCount = 0 ∧ r.1 = 0 then rawP r ∪ W else rawP r
  have hrawP_m : ∀ r, MeasurableSet (rawP r) := fun r => by
    dsimp [rawP]; cases eIdx r with
    | inl p => exact hBm p.1 p.2
    | inr j => exact hWpm j
  have hrawP_disj_W : ∀ r, remCount = 0 → Disjoint (rawP r) W := by
    intro r hr0
    dsimp [rawP]
    cases he : eIdx r with
    | inl p =>
      rw [Set.disjoint_iUnion_right]
      intro i
      by_cases hi : p.1 = i
      · subst hi; exact hBremd p.1 p.2
      · exact Disjoint.mono ((hBu p.1 ▸ Set.subset_union_left.trans' (Set.subset_iUnion (B p.1) p.2)))
          (hBu i ▸ Set.subset_union_right) (hQd hi)
    | inr j => exact absurd j.2 (by omega)
  have hrawP_disj : Pairwise (Function.onFun Disjoint rawP) := by
    intro r₁ r₂ hne
    dsimp only [Function.onFun, rawP]
    have hne' : eIdx r₁ ≠ eIdx r₂ := fun h' => hne (eIdx.injective h')
    cases h1 : eIdx r₁ with
    | inl p₁ =>
      cases h2 : eIdx r₂ with
      | inl p₂ =>
        by_cases hi : p₁.1 = p₂.1
        · rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
          dsimp at hi; subst hi
          have hj : j₁ ≠ j₂ := fun h' => hne' (by rw [h1, h2, h'])
          exact hBd i₁ hj
        · exact Disjoint.mono (hBu p₁.1 ▸ Set.subset_union_left.trans' (Set.subset_iUnion (B p₁.1) p₁.2))
            (hBu p₂.1 ▸ Set.subset_union_left.trans' (Set.subset_iUnion (B p₂.1) p₂.2)) (hQd hi)
      | inr j₂ =>
        have hsub : Wp j₂ ⊆ W := by
          have hpos : 0 < remCount := Nat.pos_of_ne_zero (fun h0 => absurd j₂.2 (by omega))
          rw [← hWpu hpos]; exact Set.subset_iUnion Wp j₂
        refine Disjoint.mono_right hsub ?_
        rw [Set.disjoint_iUnion_right]
        intro i
        by_cases hi : p₁.1 = i
        · subst hi; exact hBremd p₁.1 p₁.2
        · exact Disjoint.mono (hBu p₁.1 ▸ Set.subset_union_left.trans' (Set.subset_iUnion (B p₁.1) p₁.2))
            (hBu i ▸ Set.subset_union_right) (hQd hi)
    | inr j₁ =>
      cases h2 : eIdx r₂ with
      | inl p₂ =>
        have hsub : Wp j₁ ⊆ W := by
          have hpos : 0 < remCount := Nat.pos_of_ne_zero (fun h0 => absurd j₁.2 (by omega))
          rw [← hWpu hpos]; exact Set.subset_iUnion Wp j₁
        refine Disjoint.mono_left hsub ?_
        rw [Set.disjoint_iUnion_left]
        intro i
        by_cases hi : i = p₂.1
        · subst hi; exact (hBremd p₂.1 p₂.2).symm
        · exact Disjoint.mono (hBu i ▸ Set.subset_union_right)
            (hBu p₂.1 ▸ Set.subset_union_left.trans' (Set.subset_iUnion (B p₂.1) p₂.2)) (hQd hi)
      | inr j₂ =>
        have hj : j₁ ≠ j₂ := fun h' => hne' (by rw [h1, h2, h'])
        exact hWpd hj
  have hPm : ∀ r, MeasurableSet (P r) := fun r => by
    dsimp [P]; split_ifs
    · exact (hrawP_m r).union hWm
    · exact hrawP_m r
  have hPd : Pairwise (Function.onFun Disjoint P) := by
    intro r₁ r₂ hne
    dsimp only [Function.onFun, P]
    split_ifs with h1 h2 h2
    · exact absurd (Fin.ext (h1.2.trans h2.2.symm)) hne
    · exact Disjoint.union_left (hrawP_disj hne) (hrawP_disj_W r₂ h1.1).symm
    · exact Disjoint.union_right (hrawP_disj hne) (hrawP_disj_W r₁ h2.1)
    · exact hrawP_disj hne
  have hPu : (⋃ r, P r) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hxQ : x ∈ ⋃ i, Q i := by rw [hQu]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxQ
    rw [← hBu i] at hi
    rcases hi with hB' | hrem'
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hB'
      refine ⟨eIdx.symm (Sum.inl ⟨i, j⟩), ?_⟩
      dsimp [P, rawP]
      split_ifs
      · exact Or.inl (by simpa using hj)
      · simpa using hj
    · have hxW : x ∈ W := Set.mem_iUnion.mpr ⟨i, hrem'⟩
      by_cases hr0 : remCount = 0
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp [P, hr0, hxW]
      · have hxWp : x ∈ ⋃ j, Wp j := by rw [hWpu (by omega)]; exact hxW
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxWp
        refine ⟨eIdx.symm (Sum.inr j), ?_⟩
        dsimp [P, rawP]
        rw [if_neg (fun hc => hr0 hc.1)]
        simpa using hj
  have hPv : ∀ r, (μ (P r)).toReal = unit := by
    intro r
    have hraw_val : (μ (rawP r)).toReal = unit := by
      dsimp [rawP]; cases eIdx r with
      | inl p => exact hBv p.1 p.2
      | inr j => exact hWpv j
    dsimp [P]
    split_ifs with hr
    · rw [measure_union (hrawP_disj_W r hr.1) hWm,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hraw_val, hW_val, hr.1]
      simp
    · exact hraw_val
  refine ⟨P, hPm, hPd, hPu, hPv, ?_⟩
  -- Now relate homHypergraph h E P to homHypergraph h E Q minus tuples hitting W (or P 0 if remCount = 0)
  let BadV : Set V := if remCount = 0 then P ⟨0, by omega⟩ else W
  have hBadV_m : MeasurableSet BadV := by dsimp [BadV]; split_ifs <;> [exact hPm _; exact hWm]
  have hBadV_le : (μ BadV).toReal ≤ ((max m 1 : ℕ) : ℝ) * unit := by
    dsimp [BadV]
    split_ifs
    · rw [hPv]
      have h1 : (1 : ℝ) ≤ ((max m 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right m 1
      nlinarith
    · have hm_le : (m : ℝ) ≤ ((max m 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left m 1
      nlinarith
  -- Wait: if m = 0, then Q has 0 parts so Q union = ∅ ≠ univ, impossible since μ(univ) > 0!
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    subst hm0'
    have : (Set.univ : Set V) = ∅ := by simpa using hQu.symm
    rw [this, measure_empty, ENNReal.toReal_zero] at hμpos
    linarith
  have hBadV_le_m : (μ BadV).toReal ≤ (m : ℝ) * unit := by
    have : max m 1 = m := max_eq_left hm1
    rwa [this] at hBadV_le
  -- Every tuple v ∈ homHypergraph(Q) with all v r ∉ BadV lies in homHypergraph(P)!
  have hgood_part : ∀ r : Fin k, Disjoint (P r) BadV → ∃ i : Fin m, P r ⊆ Q i := by
    intro r hdisj
    by_cases hr0 : remCount = 0
    · have hrne : r.1 ≠ 0 := by
        intro h0
        have hr_eq : r = ⟨0, by omega⟩ := Fin.ext h0
        have hBad : BadV = P r := by simp [BadV, hr0, hr_eq]
        rw [hBad, disjoint_self, Set.bot_eq_empty] at hdisj
        have := hPv r
        rw [hdisj, measure_empty, ENNReal.toReal_zero] at this
        linarith
      have hPr : P r = rawP r := by simp [P, hrne]
      rw [hPr]
      dsimp [rawP]
      cases he : eIdx r with
      | inl p => exact ⟨p.1, hBu p.1 ▸ Set.subset_union_left.trans' (Set.subset_iUnion (B p.1) p.2)⟩
      | inr j => exact absurd j.2 (by omega)
    · have hPr : P r = rawP r := by simp [P, hr0]
      have hBad : BadV = W := by simp [BadV, hr0]
      rw [hPr] at hdisj ⊢
      rw [hBad] at hdisj
      dsimp [rawP] at hdisj ⊢
      cases he : eIdx r with
      | inl p => exact ⟨p.1, hBu p.1 ▸ Set.subset_union_left.trans' (Set.subset_iUnion (B p.1) p.2)⟩
      | inr j =>
        rw [he] at hdisj
        have hsub : Wp j ⊆ W := by rw [← hWpu (by omega)]; exact Set.subset_iUnion Wp j
        have hemp : Wp j = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj |> fun h' =>
          (Set.inter_eq_left.mpr hsub).symm.trans h'
        have := hWpv j
        rw [hemp, measure_empty, ENNReal.toReal_zero] at this
        linarith
  have hsub_hom : {v : Fin h → V | Finset.univ.image v ∈ homHypergraph h E Q} \
      (⋃ r : Fin h, {v : Fin h → V | v r ∈ BadV}) ⊆
      {v : Fin h → V | Finset.univ.image v ∈ homHypergraph h E P} := by
    rintro v ⟨hvQ, hvNotBad⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hvNotBad
    simp only [Set.mem_ofPred_eq, homHypergraph] at hvQ ⊢
    obtain ⟨idxQ, hQhom, w, hw, heq⟩ := hvQ
    obtain ⟨σ, hσ⟩ := (ordered_mem_completePartite_iff (fun r => Q (idxQ r)) hQhom.1 v).mp ⟨w, hw, heq⟩
    have hch : ∀ r : Fin h, ∃ a : Fin k, v r ∈ P a := fun r => by
      have : v r ∈ ⋃ a, P a := by rw [hPu]; trivial
      exact Set.mem_iUnion.mp this
    choose idxP hidxP using hch
    have hPsubQ : ∀ r : Fin h, P (idxP r) ⊆ Q (idxQ (σ r)) := by
      intro r
      have hdisj : Disjoint (P (idxP r)) BadV := by
        -- Show idxP r is not a BadV piece!
        by_cases hr0 : remCount = 0
        · have hne : (idxP r).1 ≠ 0 := by
            intro h0
            have h1 : idxP r = ⟨0, by omega⟩ := Fin.ext h0
            have : v r ∈ BadV := by simp [BadV, hr0, ← h1, hidxP r]
            exact hvNotBad r this
          have h1 : BadV = P ⟨0, by omega⟩ := by simp [BadV, hr0]
          rw [h1]
          exact hPd (fun heq' => hne (congrArg Fin.val heq'))
        · have hBad : BadV = W := by simp [BadV, hr0]
          rw [hBad]
          have hPr : P (idxP r) = rawP (idxP r) := by simp [P, hr0]
          rw [hPr]; dsimp [rawP]
          cases he : eIdx (idxP r) with
          | inl p =>
            rw [Set.disjoint_iUnion_right]; intro i
            by_cases hi : p.1 = i
            · subst hi; exact hBremd p.1 p.2
            · exact Disjoint.mono (hBu p.1 ▸ Set.subset_union_left.trans' (Set.subset_iUnion (B p.1) p.2))
                (hBu i ▸ Set.subset_union_right) (hQd hi)
          | inr j =>
            exfalso
            have hvWp : v r ∈ Wp j := by
              have h1 := hidxP r
              rw [hPr] at h1; dsimp [rawP] at h1; rw [he] at h1; exact h1
            have : v r ∈ BadV := by
              rw [hBad, ← hWpu (by omega)]; exact Set.mem_iUnion.mpr ⟨j, hvWp⟩
            exact hvNotBad r this
      obtain ⟨i, hi⟩ := hgood_part (idxP r) hdisj
      have hsame_i : i = idxQ (σ r) := by
        by_contra hne
        exact Set.disjoint_left.mp (hQd hne) (hi (hidxP r)) (hσ r)
      rwa [← hsame_i]
    have hPhom : IsHomogeneousHyp E (fun r => P (idxP r)) := by
      refine ⟨fun r₁ r₂ hne => Disjoint.mono (hPsubQ r₁) (hPsubQ r₂)
        (hQhom.1 (fun h' => hne (σ.injective h'))), ?_⟩
      rcases hQhom.2 with hall | hnone
      · refine Or.inl fun u hu => ?_
        have h1 := hall (fun j => u (σ.symm j)) (fun j => by simpa using hPsubQ (σ.symm j) (hu (σ.symm j)))
        have himg : Finset.univ.image u = Finset.univ.image (fun j => u (σ.symm j)) := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨r, hr⟩ => ⟨σ r, by simpa using hr⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, hj⟩⟩
        rwa [himg]
      · refine Or.inr fun u hu => ?_
        have h1 := hnone (fun j => u (σ.symm j)) (fun j => by simpa using hPsubQ (σ.symm j) (hu (σ.symm j)))
        have himg : Finset.univ.image u = Finset.univ.image (fun j => u (σ.symm j)) := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨r, hr⟩ => ⟨σ r, by simpa using hr⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, hj⟩⟩
        rwa [himg]
    exact ⟨idxP, hPhom, v, hidxP, rfl⟩
  -- Bound measure of ⋃ r, {v | v r ∈ BadV} ≤ h * (μ BadV) * (μ univ)^(h-1) ≤ (h*m/k) * μ(univ)^h ≤ (ε/2) * μ(univ)^h
  have hbad_meas : ((Measure.pi (fun _ : Fin h => μ)) (⋃ r : Fin h, {v : Fin h → V | v r ∈ BadV})).toReal ≤
      (ε / 2) * (μ Set.univ).toReal ^ h := by
    have h1 : (Measure.pi (fun _ : Fin h => μ)) (⋃ r : Fin h, {v : Fin h → V | v r ∈ BadV}) ≤
        ∑ r : Fin h, (Measure.pi (fun _ : Fin h => μ)) {v : Fin h → V | v r ∈ BadV} :=
      measure_iUnion_fintype_le _ _
    have h1R := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) h1
    rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at h1R
    have hterm : ∀ r : Fin h,
        ((Measure.pi (fun _ : Fin h => μ)) {v : Fin h → V | v r ∈ BadV}).toReal =
          (μ BadV).toReal * (μ Set.univ).toReal ^ (h - 1) := by
      intro r
      have hset : {v : Fin h → V | v r ∈ BadV} =
          Set.univ.pi (fun j => if j = r then BadV else Set.univ) := by ext v; simp [Set.mem_pi]
      rw [hset, Measure.pi_pi, ENNReal.toReal_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [↓reduceIte]
      congr 1
      have hcongr : ∏ j ∈ Finset.univ.erase r, (μ (if j = r then BadV else Set.univ)).toReal =
          ∏ _ ∈ Finset.univ.erase r, (μ Set.univ).toReal :=
        Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.mem_erase.mp hj).1]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
    simp_rw [hterm] at h1R
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1R
    have hkm : (h : ℝ) * (m : ℝ) / (k : ℝ) ≤ ε / 2 := by
      have hk_ge : 2 * (M : ℝ) * (h : ℝ) / ε ≤ (k : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hk)
      have hmM' : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
      have h2 : 2 * (M : ℝ) * (h : ℝ) ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hk_ge
      rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hpow_eq : unit * (μ Set.univ).toReal ^ (h - 1) = (μ Set.univ).toReal ^ h / (k : ℝ) := by
      dsimp [unit]
      rw [div_mul_eq_mul_div, mul_comm, show (μ Set.univ).toReal ^ (h - 1) * (μ Set.univ).toReal =
        (μ Set.univ).toReal ^ h by rw [← pow_succ, Nat.sub_add_cancel hh]]
    calc ((Measure.pi (fun _ : Fin h => μ)) (⋃ r : Fin h, {v : Fin h → V | v r ∈ BadV})).toReal
        ≤ (h : ℝ) * ((μ BadV).toReal * (μ Set.univ).toReal ^ (h - 1)) := h1R
      _ ≤ (h : ℝ) * (((m : ℝ) * unit) * (μ Set.univ).toReal ^ (h - 1)) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg h)
          exact mul_le_mul_of_nonneg_right hBadV_le_m (pow_nonneg hμpos.le _)
      _ = ((h : ℝ) * (m : ℝ) / (k : ℝ)) * (μ Set.univ).toReal ^ h := by
          rw [mul_assoc (m : ℝ), hpow_eq]; ring
      _ ≤ (ε / 2) * (μ Set.univ).toReal ^ h :=
          mul_le_mul_of_nonneg_right hkm (pow_nonneg hμpos.le h)
  -- Therefore hypergraphDensity μ (homHypergraph h E P) ≥ 1 - ε
  have hP_dens : hypergraphDensity μ h (homHypergraph h E P) ≥ 1 - ε := by
    have hμh_pos : 0 < (μ Set.univ).toReal ^ h := pow_pos hμpos h
    have hQ_sub : {v : Fin h → V | Finset.univ.image v ∈ homHypergraph h E Q} ⊆
        {v : Fin h → V | Finset.univ.image v ∈ homHypergraph h E P} ∪
        (⋃ r : Fin h, {v : Fin h → V | v r ∈ BadV}) := by
      intro v hv
      by_cases hb : v ∈ ⋃ r : Fin h, {v : Fin h → V | v r ∈ BadV}
      · exact Or.inr hb
      · exact Or.inl (hsub_hom ⟨hv, hb⟩)
    have h1 := measure_mono (μ := Measure.pi (fun _ : Fin h => μ)) hQ_sub
    have h2 := le_trans h1 (measure_union_le _ _)
    have h2R := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h2
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2R
    have hQ_ge : (1 - ε / 2) * (μ Set.univ).toReal ^ h ≤ hypergraphMeas μ h (homHypergraph h E Q) :=
      (le_div_iff₀ hμh_pos).mp hQdens
    unfold hypergraphDensity
    rw [ge_iff_le, le_div_iff₀ hμh_pos]
    unfold hypergraphMeas at hQ_ge ⊢
    linarith
  -- Finally, connect hypergraphMeas μ h (homHypergraph h E P) to # of homogeneous h-subsets of Fin k!
  have hP_meas_eq : hypergraphMeas μ h (homHypergraph h E P) =
      (((Finset.univ : Finset (Fin h → Fin k)).filter
        (fun idx => IsHomogeneousHyp E (fun r => P (idx r)))).card : ℝ) * unit ^ h := by
    have hpart := nuSet_partition_sum μ
      {v : Fin h → V | Finset.univ.image v ∈ homHypergraph h E P}
      (measurableSet_homHypergraph h E P hPm) P hPm hPd hPu
    have hterm : ∀ idx : Fin h → Fin k,
        nuSet μ {v : Fin h → V | Finset.univ.image v ∈ homHypergraph h E P} (fun r => P (idx r)) =
          if IsHomogeneousHyp E (fun r => P (idx r)) then unit ^ h else 0 := by
      intro idx
      split_ifs with hhom
      · have hsub : Set.univ.pi (fun r => P (idx r)) ⊆
            {v : Fin h → V | Finset.univ.image v ∈ homHypergraph h E P} := by
          intro v hv
          exact ⟨idx, hhom, v, fun r => hv r (Set.mem_univ r), rfl⟩
        unfold nuSet
        rw [Set.inter_eq_left.mpr hsub, Measure.pi_pi, ENNReal.toReal_prod]
        simp [hPv]
      · have hemp : Set.univ.pi (fun r => P (idx r)) ∩
            {v : Fin h → V | Finset.univ.image v ∈ homHypergraph h E P} = ∅ := by
          ext v
          simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hv hvHom
          obtain ⟨idx', hhom', w, hw, heq⟩ := hvHom
          obtain ⟨σ, hσ⟩ := (ordered_mem_completePartite_iff (fun r => P (idx' r)) hhom'.1 v).mp ⟨w, hw, heq⟩
          have hidx_eq : ∀ r, idx r = idx' (σ r) := fun r => by
            by_contra hne
            exact Set.disjoint_left.mp (hPd hne) (hv r) (hσ r)
          apply hhom
          have hfun : (fun r => P (idx r)) = (fun r => P (idx' (σ r))) := by
            funext r; rw [hidx_eq r]
          rw [hfun]
          refine ⟨fun r₁ r₂ hne => hhom'.1 (fun h' => hne (σ.injective h')), ?_⟩
          rcases hhom'.2 with hall | hnone
          · refine Or.inl fun u hu => ?_
            have h1 := hall (fun j => u (σ.symm j)) (fun j => by simpa using hu (σ.symm j))
            have himg : Finset.univ.image u = Finset.univ.image (fun j => u (σ.symm j)) := by
              ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨r, hr⟩ => ⟨σ r, by simpa using hr⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, hj⟩⟩
            rwa [himg]
          · refine Or.inr fun u hu => ?_
            have h1 := hnone (fun j => u (σ.symm j)) (fun j => by simpa using hu (σ.symm j))
            have himg : Finset.univ.image u = Finset.univ.image (fun j => u (σ.symm j)) := by
              ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨r, hr⟩ => ⟨σ r, by simpa using hr⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, hj⟩⟩
            rwa [himg]
        unfold nuSet
        rw [hemp, measure_empty, ENNReal.toReal_zero]
    unfold hypergraphMeas
    rw [hpart]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  -- Count ordered homogeneous tuples = h! * (# homogeneous h-subsets)
  let HomOrd : Finset (Fin h → Fin k) :=
    Finset.univ.filter (fun idx => IsHomogeneousHyp E (fun r => P (idx r)))
  let HomSub : Finset (Finset (Fin k)) :=
    ((Finset.univ : Finset (Fin k)).powersetCard h).filter (fun I => IsHomogeneousHypSub E P I)
  have hord_inj : ∀ idx ∈ HomOrd, Function.Injective idx := by
    intro idx hidx r₁ r₂ heq
    have hhom := (Finset.mem_filter.mp hidx).2
    by_contra hne
    have hdisj := hhom.1 hne
    dsimp only [Function.onFun] at hdisj
    rw [heq, disjoint_self, Set.bot_eq_empty] at hdisj
    have := hPv (idx r₂)
    rw [hdisj, measure_empty, ENNReal.toReal_zero] at this
    linarith
  have hord_le : HomOrd.card ≤ h.factorial * HomSub.card := by
    have hmap : ∀ idx ∈ HomOrd, Finset.univ.image idx ∈ HomSub := by
      intro idx hidx
      have hinj := hord_inj idx hidx
      have hhom := (Finset.mem_filter.mp hidx).2
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩, ?_⟩
      rcases hhom.2 with hall | hnone
      · refine Or.inl fun v hv => ?_
        have h1 := hall (fun r => v ⟨idx r, Finset.mem_image_of_mem idx (Finset.mem_univ r)⟩)
          (fun r => hv ⟨idx r, Finset.mem_image_of_mem idx (Finset.mem_univ r)⟩)
        have himg : Finset.univ.image v =
            Finset.univ.image (fun r => v ⟨idx r, Finset.mem_image_of_mem idx (Finset.mem_univ r)⟩) := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨a, ha⟩, rfl⟩
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
            exact ⟨r, rfl⟩
          · rintro ⟨r, rfl⟩
            exact ⟨⟨idx r, Finset.mem_image_of_mem idx (Finset.mem_univ r)⟩, rfl⟩
        rwa [himg]
      · refine Or.inr fun v hv => ?_
        have h1 := hnone (fun r => v ⟨idx r, Finset.mem_image_of_mem idx (Finset.mem_univ r)⟩)
          (fun r => hv ⟨idx r, Finset.mem_image_of_mem idx (Finset.mem_univ r)⟩)
        have himg : Finset.univ.image v =
            Finset.univ.image (fun r => v ⟨idx r, Finset.mem_image_of_mem idx (Finset.mem_univ r)⟩) := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨a, ha⟩, rfl⟩
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
            exact ⟨r, rfl⟩
          · rintro ⟨r, rfl⟩
            exact ⟨⟨idx r, Finset.mem_image_of_mem idx (Finset.mem_univ r)⟩, rfl⟩
        rwa [himg]
    have hcov : HomOrd ⊆ HomSub.biUnion (fun I => HomOrd.filter (fun idx => Finset.univ.image idx = I)) := by
      intro idx hidx
      rw [Finset.mem_biUnion]
      exact ⟨Finset.univ.image idx, hmap idx hidx, Finset.mem_filter.mpr ⟨hidx, rfl⟩⟩
    have hfib : ∀ I ∈ HomSub, (HomOrd.filter (fun idx => Finset.univ.image idx = I)).card ≤ h.factorial := by
      intro I hI
      have hIcard : I.card = h := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
      let eI : I ≃ Fin h := (Finset.equivFin I).trans (Equiv.cast (congrArg Fin hIcard))
      calc (HomOrd.filter (fun idx => Finset.univ.image idx = I)).card
          = Fintype.card (HomOrd.filter (fun idx => Finset.univ.image idx = I)) := (Fintype.card_coe _).symm
        _ ≤ Fintype.card (Equiv.Perm (Fin h)) := by
            refine Fintype.card_le_of_injective
              (fun idx : {x // x ∈ HomOrd.filter (fun idx => Finset.univ.image idx = I)} =>
                have hmem := Finset.mem_filter.mp idx.2
                have hinj := hord_inj idx.1 hmem.1
                let f : Fin h → Fin h := fun r =>
                  eI ⟨idx.1 r, (Finset.ext_iff.mp hmem.2 (idx.1 r)).mp (Finset.mem_image_of_mem idx.1 (Finset.mem_univ r))⟩
                have hfinj : Function.Injective f := fun r₁ r₂ h12 =>
                  hinj (congrArg Subtype.val (eI.injective h12))
                Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)) ?_
            intro a b heq
            ext r
            have h1 := Equiv.congr_fun heq r
            exact congrArg Fin.val (congrArg Subtype.val (eI.injective h1))
        _ = h.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
    calc HomOrd.card
        ≤ (HomSub.biUnion (fun I => HomOrd.filter (fun idx => Finset.univ.image idx = I))).card :=
          Finset.card_le_card hcov
      _ = ∑ I ∈ HomSub, (HomOrd.filter (fun idx => Finset.univ.image idx = I)).card :=
          Finset.card_biUnion (fun I₁ _ I₂ _ hne => by
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro idx h1 h2; rw [Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2))
      _ ≤ ∑ _ ∈ HomSub, h.factorial := Finset.sum_le_sum hfib
      _ = h.factorial * HomSub.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hHomSub_ge : (1 - ε) * (k.choose h : ℝ) ≤ (HomSub.card : ℝ) := by
    have h1 : (1 - ε) * (k : ℝ) ^ h ≤ (HomOrd.card : ℝ) := by
      unfold hypergraphDensity at hP_dens
      rw [hP_meas_eq] at hP_dens
      have hratio : unit ^ h / (μ Set.univ).toReal ^ h = 1 / (k : ℝ) ^ h := by
        dsimp [unit]; rw [div_pow]
        have hμne : (μ Set.univ).toReal ^ h ≠ 0 := (pow_pos hμpos h).ne'
        field_simp
      rw [mul_div_assoc, hratio, mul_one_div, ge_iff_le, le_div_iff₀ (pow_pos hk_pos h)] at hP_dens
      exact hP_dens
    have hfac_choose : (h.factorial : ℝ) * (k.choose h : ℝ) ≤ (k : ℝ) ^ h := by
      have hnat : h.factorial * k.choose h ≤ k ^ h := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow k h
      exact_mod_cast hnat
    have hord_leR : (HomOrd.card : ℝ) ≤ (h.factorial : ℝ) * (HomSub.card : ℝ) := by
      exact_mod_cast hord_le
    have hfac_pos : (0 : ℝ) < (h.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos h)
    by_cases hε1 : 1 ≤ ε
    · have : (1 - ε) * (k.choose h : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith [Nat.cast_nonneg (α := ℝ) HomSub.card]
    · have h2 : (1 - ε) * ((h.factorial : ℝ) * (k.choose h : ℝ)) ≤ (1 - ε) * (k : ℝ) ^ h :=
        mul_le_mul_of_nonneg_left hfac_choose (by linarith)
      nlinarith
  have hpart_sub : HomSub.card +
      (((Finset.univ : Finset (Fin k)).powersetCard h).filter
        (fun I => ¬ IsHomogeneousHypSub E P I)).card = k.choose h := by
    have hu : HomSub ∪ (((Finset.univ : Finset (Fin k)).powersetCard h).filter
        (fun I => ¬ IsHomogeneousHypSub E P I)) =
        (Finset.univ : Finset (Fin k)).powersetCard h := by
      ext I; simp only [HomSub, Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint HomSub (((Finset.univ : Finset (Fin k)).powersetCard h).filter
        (fun I => ¬ IsHomogeneousHypSub E P I)) := by
      rw [Finset.disjoint_left]
      intro I h1 h2
      simp only [HomSub, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_powersetCard, Finset.card_fin]
  have hpart_subR : (HomSub.card : ℝ) +
      ((((Finset.univ : Finset (Fin k)).powersetCard h).filter
        (fun I => ¬ IsHomogeneousHypSub E P I)).card : ℝ) = (k.choose h : ℝ) := by
    exact_mod_cast hpart_sub
  linarith

/-! Claim statements for Module 3 -/

/-- Lemma 9.2 (Azuma concentration for random bijection hypergraph matching). -/
def claim_27 : Prop :=
  ∀ (k n Δ : ℕ), 1 ≤ k → k ≤ n → 1 ≤ Δ → ∀ (lam : ℝ), 0 ≤ lam →
    ∀ (H F : Finset (Finset (Fin n))),
      (∀ e ∈ H, e.card = k) →
      (∀ e ∈ F, e.card = k) →
      (∀ v : Fin n, hypDeg H v ≤ Δ) →
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun f : Equiv.Perm (Fin n) =>
        lam * Real.sqrt (n : ℝ) <
          |((H.filter (fun e => e.image f ∈ F)).card : ℝ) -
            (H.card : ℝ) * (F.card : ℝ) / (n.choose k : ℝ)|)).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        2 * Real.exp (-(lam ^ 2) / (2 * (2 * (k : ℝ) + 1) ^ 2 * (Δ : ℝ) ^ 2))

/-- Theorem 9.1 (tight random embedding construction). -/
def claim_26 : Prop :=
  ∀ (d Δ : ℕ), 1 ≤ d → 1 ≤ Δ → ∀ (ε : ℝ), 0 < ε →
    ∀ (n : ℕ), (512 : ℝ) * ε⁻¹ ^ 3 * (d : ℝ) ^ 9 * (Δ : ℝ) ^ 3 ≤ (n : ℝ) →
      ∀ (H : Finset (Finset (Fin n))),
        (∀ e ∈ H, e.card = d + 1) →
        (∀ v : Fin n, 1 ≤ hypDeg H v) →
        (∀ v : Fin n, hypDeg H v ≤ Δ) →
        ∀ (P : Finset (Fin d → ℝ)), P.card = n →
          ∀ (c : ℝ),
            (∀ q : Fin d → ℝ,
              (((P.powersetCard (d + 1)).filter
                (fun S : Finset (Fin d → ℝ) =>
                  q ∈ convexHull ℝ (S : Set (Fin d → ℝ)))).card : ℝ) ≤
                c * (n.choose (d + 1) : ℝ)) →
            ∃ f : Fin n ≃ P,
              ∀ q : Fin d → ℝ,
                ((H.filter (fun e : Finset (Fin n) =>
                  q ∈ convexHull ℝ ((fun v => (f v : Fin d → ℝ)) '' (e : Set (Fin n))))).card : ℝ) ≤
                  (c + ε) * (H.card : ℝ)

/-- Theorem 1.6 (tightness of c(d) for bounded degree hypergraphs). -/
def claim_8 : Prop :=
  ∀ (d Δ : ℕ), 1 ≤ d → 1 ≤ Δ → ∀ (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (H : Finset (Finset (Fin n))),
        (∀ e ∈ H, e.card = d + 1) →
        (∀ v : Fin n, 1 ≤ hypDeg H v) →
        (∀ v : Fin n, hypDeg H v ≤ Δ) →
        overlapNumber d H ≤ cDim d + ε

/-! Part 1: Discrete Azuma-Hoeffding on Equiv.Perm (Fin n) -/

def prefixSet (n a : ℕ) (f : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun g => ∀ i : Fin n, i.1 < a → g i = f i)

lemma mem_prefixSet {n a : ℕ} {f g : Equiv.Perm (Fin n)} :
    g ∈ prefixSet n a f ↔ ∀ i : Fin n, i.1 < a → g i = f i := by
  simp [prefixSet]

lemma self_mem_prefixSet (n a : ℕ) (f : Equiv.Perm (Fin n)) :
    f ∈ prefixSet n a f := by
  simp [mem_prefixSet]

lemma prefixSet_nonempty (n a : ℕ) (f : Equiv.Perm (Fin n)) :
    (prefixSet n a f).Nonempty :=
  ⟨f, self_mem_prefixSet n a f⟩

lemma prefixSet_eq_of_mem {n a : ℕ} {f g : Equiv.Perm (Fin n)}
    (hg : g ∈ prefixSet n a f) : prefixSet n a g = prefixSet n a f := by
  ext h
  simp only [mem_prefixSet] at hg ⊢
  constructor
  · intro hh i hi; rw [hh i hi, hg i hi]
  · intro hh i hi; rw [hh i hi, ← hg i hi]

lemma prefixSet_zero (n : ℕ) (f : Equiv.Perm (Fin n)) :
    prefixSet n 0 f = Finset.univ := by
  ext g; simp [mem_prefixSet]

lemma prefixSet_self (n : ℕ) (f : Equiv.Perm (Fin n)) :
    prefixSet n n f = {f} := by
  ext g
  simp only [mem_prefixSet, Finset.mem_singleton]
  constructor
  · intro h; exact Equiv.ext fun i => h i i.2
  · rintro rfl i _; rfl

lemma prefixSet_succ_subset (n a : ℕ) (f : Equiv.Perm (Fin n)) :
    prefixSet n (a + 1) f ⊆ prefixSet n a f := by
  intro g hg
  rw [mem_prefixSet] at hg ⊢
  intro i hi
  exact hg i (Nat.lt_succ_of_lt hi)

lemma prefixSet_card_eq (n a : ℕ) (f₁ f₂ : Equiv.Perm (Fin n)) :
    (prefixSet n a f₁).card = (prefixSet n a f₂).card := by
  refine Finset.card_bij (fun g _ => f₂ * f₁⁻¹ * g) ?_ ?_ ?_
  · intro g hg
    rw [mem_prefixSet] at hg ⊢
    intro i hi
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hg i hi]
    exact congrArg f₂ (f₁.symm_apply_apply i)
  · intro g₁ _ g₂ _ h
    exact mul_left_cancel h
  · intro g hg
    refine ⟨f₁ * f₂⁻¹ * g, ?_, ?_⟩
    · rw [mem_prefixSet] at hg ⊢
      intro i hi
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hg i hi]
      exact congrArg f₁ (f₂.symm_apply_apply i)
    · group

noncomputable def condExp (n a : ℕ) (Y : Equiv.Perm (Fin n) → ℝ)
    (f : Equiv.Perm (Fin n)) : ℝ :=
  (∑ g ∈ prefixSet n a f, Y g) / ((prefixSet n a f).card : ℝ)

lemma condExp_zero (n : ℕ) (Y : Equiv.Perm (Fin n) → ℝ) (f : Equiv.Perm (Fin n)) :
    condExp n 0 Y f = (∑ g : Equiv.Perm (Fin n), Y g) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  simp [condExp, prefixSet_zero]

lemma condExp_self (n : ℕ) (Y : Equiv.Perm (Fin n) → ℝ) (f : Equiv.Perm (Fin n)) :
    condExp n n Y f = Y f := by
  simp [condExp, prefixSet_self]

lemma condExp_eq_of_mem {n a : ℕ} {Y : Equiv.Perm (Fin n) → ℝ}
    {f g : Equiv.Perm (Fin n)} (hg : g ∈ prefixSet n a f) :
    condExp n a Y g = condExp n a Y f := by
  simp [condExp, prefixSet_eq_of_mem hg]

lemma condExp_sum {n a : ℕ} {ι : Type*} (s : Finset ι)
    (X : ι → Equiv.Perm (Fin n) → ℝ) (f : Equiv.Perm (Fin n)) :
    condExp n a (fun g => ∑ i ∈ s, X i g) f = ∑ i ∈ s, condExp n a (X i) f := by
  simp only [condExp, ← Finset.sum_div]
  rw [Finset.sum_comm]

lemma sum_prefixSet_condExp_succ (n a : ℕ) (Y : Equiv.Perm (Fin n) → ℝ)
    (f : Equiv.Perm (Fin n)) :
    ∑ g ∈ prefixSet n a f, condExp n (a + 1) Y g = ∑ g ∈ prefixSet n a f, Y g := by
  set S := prefixSet n a f
  let cl : Equiv.Perm (Fin n) → Finset (Equiv.Perm (Fin n)) := fun g => prefixSet n (a + 1) g
  have hmaps : ∀ g ∈ S, cl g ∈ S.image cl := fun g hg => Finset.mem_image_of_mem cl hg
  rw [← Finset.sum_fiberwise_of_maps_to hmaps,
      ← Finset.sum_fiberwise_of_maps_to hmaps (f := Y)]
  refine Finset.sum_congr rfl fun C hC => ?_
  rcases Finset.mem_image.mp hC with ⟨h, hhS, rfl⟩
  have hfib : S.filter (fun g => cl g = cl h) = cl h := by
    ext g
    simp only [Finset.mem_filter, cl, S]
    constructor
    · rintro ⟨_, hEq⟩
      rw [← hEq]
      exact self_mem_prefixSet n (a + 1) g
    · intro hg
      exact ⟨prefixSet_eq_of_mem hhS ▸ prefixSet_succ_subset n a h hg,
        prefixSet_eq_of_mem hg⟩
  rw [hfib]
  have hconst : ∀ g ∈ cl h, condExp n (a + 1) Y g = condExp n (a + 1) Y h :=
    fun g hg => condExp_eq_of_mem hg
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, condExp]
  have hpos : ((cl h).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (prefixSet_nonempty n (a + 1) h).card_pos.ne'
  exact mul_div_cancel₀ _ hpos

lemma sum_prefixSet_diff_zero (n a : ℕ) (Y : Equiv.Perm (Fin n) → ℝ)
    (f : Equiv.Perm (Fin n)) :
    ∑ g ∈ prefixSet n a f, (condExp n (a + 1) Y g - condExp n a Y f) = 0 := by
  rw [Finset.sum_sub_distrib, sum_prefixSet_condExp_succ, Finset.sum_const, nsmul_eq_mul, condExp]
  have hpos : ((prefixSet n a f).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (prefixSet_nonempty n a f).card_pos.ne'
  rw [mul_div_cancel₀ _ hpos, sub_self]

lemma hoeffding_finite_step {α : Type*} (S : Finset α) (d : α → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hsum : ∑ x ∈ S, d x = 0) (hbnd : ∀ x ∈ S, |d x| ≤ t) (s : ℝ) :
    ∑ x ∈ S, Real.exp (s * d x) ≤ (S.card : ℝ) * Real.exp ((s * t) ^ 2 / 2) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · have hzero : ∀ x ∈ S, d x = 0 := fun x hx =>
      abs_nonpos_iff.mp (hbnd x hx)
    have : ∑ x ∈ S, Real.exp (s * d x) = (S.card : ℝ) := by
      calc ∑ x ∈ S, Real.exp (s * d x)
          = ∑ _x ∈ S, (1 : ℝ) := Finset.sum_congr rfl (fun x hx => by simp [hzero x hx])
        _ = (S.card : ℝ) := by simp
    rw [this]
    simp
  · have hpt : ∀ x ∈ S,
        Real.exp (s * d x) ≤
          Real.cosh (s * t) + (d x / t) * Real.sinh (s * t) := by
      intro x hx
      have hdx : -t ≤ d x ∧ d x ≤ t := abs_le.mp (hbnd x hx)
      set u := d x / t
      have hu1 : 0 ≤ (1 + u) / 2 := by
        have : -1 ≤ u := by rw [le_div_iff₀ htpos]; linarith
        linarith
      have hu2 : 0 ≤ (1 - u) / 2 := by
        have : u ≤ 1 := by rw [div_le_iff₀ htpos]; linarith
        linarith
      have hsumu : (1 + u) / 2 + (1 - u) / 2 = 1 := by ring
      have hconv := convexOn_exp.2 (Set.mem_univ (s * t)) (Set.mem_univ (-(s * t))) hu1 hu2 hsumu
      have harg : ((1 + u) / 2) • (s * t) + ((1 - u) / 2) • -(s * t) = s * d x := by
        simp only [smul_eq_mul]
        calc ((1 + u) / 2) * (s * t) + ((1 - u) / 2) * -(s * t)
            = s * (u * t) := by ring
          _ = s * d x := by simp only [u]; rw [div_mul_cancel₀ _ htpos.ne']
      rw [harg] at hconv
      calc Real.exp (s * d x)
          ≤ (1 + u) / 2 * Real.exp (s * t) + (1 - u) / 2 * Real.exp (-(s * t)) := by
            simpa [smul_eq_mul] using hconv
        _ = Real.cosh (s * t) + u * Real.sinh (s * t) := by
            rw [Real.cosh_eq, Real.sinh_eq]
            ring
    calc ∑ x ∈ S, Real.exp (s * d x)
        ≤ ∑ x ∈ S, (Real.cosh (s * t) + (d x / t) * Real.sinh (s * t)) :=
          Finset.sum_le_sum hpt
      _ = (S.card : ℝ) * Real.cosh (s * t) +
            ((∑ x ∈ S, d x) / t) * Real.sinh (s * t) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              ← Finset.sum_mul, ← Finset.sum_div]
      _ = (S.card : ℝ) * Real.cosh (s * t) := by rw [hsum, zero_div, zero_mul, add_zero]
      _ ≤ (S.card : ℝ) * Real.exp ((s * t) ^ 2 / 2) := by
          gcongr
          exact Real.cosh_le_exp_half_sq (s * t)

lemma azuma_mgf_bound (n : ℕ) (Y : Equiv.Perm (Fin n) → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hstep : ∀ a < n, ∀ f : Equiv.Perm (Fin n),
      |condExp n (a + 1) Y f - condExp n a Y f| ≤ t)
    (s : ℝ) :
    ∀ a ≤ n,
      ∑ f : Equiv.Perm (Fin n), Real.exp (s * (condExp n a Y f - condExp n 0 Y f)) ≤
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * Real.exp ((a : ℝ) * (s * t) ^ 2 / 2) := by
  intro a ha
  induction a with
  | zero =>
    simp
  | succ a ih =>
    have han : a < n := ha
    let cl : Equiv.Perm (Fin n) → Finset (Equiv.Perm (Fin n)) := fun g => prefixSet n a g
    have hmaps : ∀ f ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        cl f ∈ Finset.univ.image cl := fun f _ => Finset.mem_image_of_mem cl (Finset.mem_univ f)
    have hsplit :
        ∑ f : Equiv.Perm (Fin n), Real.exp (s * (condExp n (a + 1) Y f - condExp n 0 Y f)) ≤
        (∑ f : Equiv.Perm (Fin n), Real.exp (s * (condExp n a Y f - condExp n 0 Y f))) *
          Real.exp ((s * t) ^ 2 / 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps,
          ← Finset.sum_fiberwise_of_maps_to hmaps
            (f := fun f => Real.exp (s * (condExp n a Y f - condExp n 0 Y f))),
          Finset.sum_mul]
      refine Finset.sum_le_sum fun C hC => ?_
      rcases Finset.mem_image.mp hC with ⟨h, _, rfl⟩
      have hfib : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun g => cl g = cl h) = cl h := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cl]
        constructor
        · intro hEq; rw [← hEq]; exact self_mem_prefixSet n a g
        · intro hg; exact prefixSet_eq_of_mem hg
      rw [hfib]
      have hbase_const : ∀ g ∈ cl h,
          Real.exp (s * (condExp n a Y g - condExp n 0 Y g)) =
            Real.exp (s * (condExp n a Y h - condExp n 0 Y h)) := by
        intro g hg
        rw [condExp_eq_of_mem hg, condExp_zero, condExp_zero]
      have hfact :
          ∑ g ∈ cl h, Real.exp (s * (condExp n (a + 1) Y g - condExp n 0 Y g)) =
            Real.exp (s * (condExp n a Y h - condExp n 0 Y h)) *
              ∑ g ∈ cl h, Real.exp (s * (condExp n (a + 1) Y g - condExp n a Y h)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Real.exp_add, condExp_zero, condExp_zero]
        congr 1; ring
      rw [hfact, Finset.sum_congr rfl hbase_const, Finset.sum_const, nsmul_eq_mul]
      have hstep_cl :
          ∑ g ∈ cl h, Real.exp (s * (condExp n (a + 1) Y g - condExp n a Y h)) ≤
            ((cl h).card : ℝ) * Real.exp ((s * t) ^ 2 / 2) := by
        refine hoeffding_finite_step (cl h) (fun g => condExp n (a + 1) Y g - condExp n a Y h)
          ht (sum_prefixSet_diff_zero n a Y h) ?_ s
        intro g hg
        rw [← condExp_eq_of_mem hg]
        exact hstep a han g
      calc Real.exp (s * (condExp n a Y h - condExp n 0 Y h)) *
              ∑ g ∈ cl h, Real.exp (s * (condExp n (a + 1) Y g - condExp n a Y h))
          ≤ Real.exp (s * (condExp n a Y h - condExp n 0 Y h)) *
              (((cl h).card : ℝ) * Real.exp ((s * t) ^ 2 / 2)) := by
            gcongr
        _ = ((cl h).card : ℝ) * Real.exp (s * (condExp n a Y h - condExp n 0 Y h)) *
              Real.exp ((s * t) ^ 2 / 2) := by ring
    calc ∑ f : Equiv.Perm (Fin n), Real.exp (s * (condExp n (a + 1) Y f - condExp n 0 Y f))
        ≤ (∑ f : Equiv.Perm (Fin n), Real.exp (s * (condExp n a Y f - condExp n 0 Y f))) *
            Real.exp ((s * t) ^ 2 / 2) := hsplit
      _ ≤ ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * Real.exp ((a : ℝ) * (s * t) ^ 2 / 2)) *
            Real.exp ((s * t) ^ 2 / 2) := by
          gcongr
          exact ih (Nat.le_of_succ_le ha)
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
            Real.exp (((a + 1 : ℕ) : ℝ) * (s * t) ^ 2 / 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; push_cast; ring

lemma azuma_one_sided (n : ℕ) (hn : 1 ≤ n) (Y : Equiv.Perm (Fin n) → ℝ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 ≤ α)
    (hstep : ∀ a < n, ∀ f : Equiv.Perm (Fin n),
      |condExp n (a + 1) Y f - condExp n a Y f| ≤ t) :
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun f =>
      α < Y f - condExp n 0 Y f)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      Real.exp (-(α ^ 2) / (2 * (n : ℝ) * t ^ 2)) := by
  set s := α / ((n : ℝ) * t ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 ≤ s := div_nonneg hα (mul_nonneg hn_pos.le (sq_nonneg t))
  set A := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun f =>
    α < Y f - condExp n 0 Y f)
  have hmgf := azuma_mgf_bound n Y ht.le hstep s n (le_refl n)
  have hA : (A.card : ℝ) * Real.exp (s * α) ≤
      ∑ f : Equiv.Perm (Fin n), Real.exp (s * (Y f - condExp n 0 Y f)) := by
    calc (A.card : ℝ) * Real.exp (s * α)
        = ∑ _f ∈ A, Real.exp (s * α) := by simp
      _ ≤ ∑ f ∈ A, Real.exp (s * (Y f - condExp n 0 Y f)) := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hlt : α < Y f - condExp n 0 Y f := (Finset.mem_filter.mp hf).2
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hs)
      _ ≤ ∑ f : Equiv.Perm (Fin n), Real.exp (s * (Y f - condExp n 0 Y f)) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun f => (Real.exp_pos _).le
  have hmgf' : ∑ f : Equiv.Perm (Fin n), Real.exp (s * (Y f - condExp n 0 Y f)) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * Real.exp ((n : ℝ) * (s * t) ^ 2 / 2) := by
    simpa [condExp_self] using hmgf
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hexp_pos : (0 : ℝ) < Real.exp (s * α) := Real.exp_pos _
  have hcomb : (A.card : ℝ) * Real.exp (s * α) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * Real.exp ((n : ℝ) * (s * t) ^ 2 / 2) :=
    hA.trans hmgf'
  rw [div_le_iff₀ hcard_pos]
  calc (A.card : ℝ)
      ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          Real.exp ((n : ℝ) * (s * t) ^ 2 / 2) / Real.exp (s * α) := by
        rw [le_div_iff₀ hexp_pos]; exact hcomb
    _ = Real.exp (-(α ^ 2) / (2 * (n : ℝ) * t ^ 2)) *
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        rw [mul_div_assoc, ← Real.exp_sub, mul_comm]
        congr 2
        simp only [s]
        field_simp [hn_pos.ne', ht.ne']
        ring

lemma azuma_two_sided (n : ℕ) (hn : 1 ≤ n) (Y : Equiv.Perm (Fin n) → ℝ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 ≤ α)
    (hstep : ∀ a < n, ∀ f : Equiv.Perm (Fin n),
      |condExp n (a + 1) Y f - condExp n a Y f| ≤ t) :
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun f =>
      α < |Y f - condExp n 0 Y f|)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      2 * Real.exp (-(α ^ 2) / (2 * (n : ℝ) * t ^ 2)) := by
  have hneg_ce : ∀ a f, condExp n a (fun g => -Y g) f = -condExp n a Y f := by
    intro a f; simp [condExp, Finset.sum_neg_distrib, neg_div]
  have hstep_neg : ∀ a < n, ∀ f : Equiv.Perm (Fin n),
      |condExp n (a + 1) (fun g => -Y g) f - condExp n a (fun g => -Y g) f| ≤ t := by
    intro a ha f
    rw [hneg_ce, hneg_ce]
    have : -condExp n (a + 1) Y f - -condExp n a Y f = -(condExp n (a + 1) Y f - condExp n a Y f) := by ring
    rw [this, abs_neg]
    exact hstep a ha f
  have h1 := azuma_one_sided n hn Y ht hα hstep
  have h2 := azuma_one_sided n hn (fun g => -Y g) ht hα hstep_neg
  set U := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun f =>
    α < |Y f - condExp n 0 Y f|)
  set U₁ := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun f =>
    α < Y f - condExp n 0 Y f)
  set U₂ := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun f =>
    α < -Y f - condExp n 0 (fun g => -Y g) f)
  have hsub : U ⊆ U₁ ∪ U₂ := by
    intro f hf
    simp only [U, U₁, U₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      hneg_ce] at hf ⊢
    rcases lt_abs.mp hf with hpos | hneg
    · exact Or.inl hpos
    · right; linarith
  have hcard : (U.card : ℝ) ≤ (U₁.card : ℝ) + (U₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le U₁ U₂)
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  calc (U.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
      ≤ ((U₁.card : ℝ) + (U₂.card : ℝ)) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        exact div_le_div_of_nonneg_right hcard hcard_pos.le
    _ = (U₁.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) +
          (U₂.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := add_div _ _ _
    _ ≤ Real.exp (-(α ^ 2) / (2 * (n : ℝ) * t ^ 2)) +
          Real.exp (-(α ^ 2) / (2 * (n : ℝ) * t ^ 2)) := add_le_add h1 h2
    _ = 2 * Real.exp (-(α ^ 2) / (2 * (n : ℝ) * t ^ 2)) := by ring

/-! Part 2: Hyperedge Conditional Expectation Formula and Step Bound (Lemma 9.2) -/

def availSet (n a : ℕ) (f : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ \ ((Finset.univ : Finset (Fin n)).filter (fun i => i.1 < a)).image f

lemma mem_availSet {n a : ℕ} {f : Equiv.Perm (Fin n)} {y : Fin n} :
    y ∈ availSet n a f ↔ a ≤ (f.symm y).1 := by
  simp only [availSet, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
    true_and, not_exists, not_and]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact h (f.symm y) hlt (f.apply_symm_apply y)
  · intro h i hi hfi
    have : i = f.symm y := by rw [← hfi, f.symm_apply_apply]
    omega

lemma availSet_card {n a : ℕ} (ha : a ≤ n) (f : Equiv.Perm (Fin n)) :
    (availSet n a f).card = n - a := by
  have hsub : ((Finset.univ : Finset (Fin n)).filter (fun i => i.1 < a)).image f ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [availSet, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ f.injective]
  have hfilt : ((Finset.univ : Finset (Fin n)).filter (fun i => i.1 < a)).card = a := by
    have : (Finset.univ : Finset (Fin n)).filter (fun i => i.1 < a) =
        (Finset.range a).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) ha⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro hi; exact ⟨i.1, hi, rfl⟩
      · rintro ⟨m, hm, rfl⟩; exact hm
    rw [this, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      exact Subtype.ext (congrArg Fin.val hxy)
  rw [hfilt]

lemma exists_perm_fixing_outside_and_mapping {n : ℕ} {U S₁ S₂ : Finset (Fin n)}
    (h1 : S₁ ⊆ U) (h2 : S₂ ⊆ U) (hcard : S₁.card = S₂.card) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ y, y ∉ U → σ y = y) ∧ S₁.image σ = S₂ := by
  have hcomp_card : (U \ S₁).card = (U \ S₂).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr h1,
        Finset.inter_eq_left.mpr h2, hcard]
  obtain ⟨e₁⟩ := Fintype.truncEquivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard] : Fintype.card S₁ = Fintype.card S₂)
  obtain ⟨e₂⟩ := Fintype.truncEquivOfCardEq
    (by rw [Fintype.card_coe, Fintype.card_coe, hcomp_card] : Fintype.card (U \ S₁ : Finset (Fin n)) = Fintype.card (U \ S₂ : Finset (Fin n)))
  let fwd : Fin n → Fin n := fun y =>
    if hy1 : y ∈ S₁ then (e₁ ⟨y, hy1⟩).1
    else if hy2 : y ∈ U \ S₁ then (e₂ ⟨y, hy2⟩).1
    else y
  let bwd : Fin n → Fin n := fun y =>
    if hy1 : y ∈ S₂ then (e₁.symm ⟨y, hy1⟩).1
    else if hy2 : y ∈ U \ S₂ then (e₂.symm ⟨y, hy2⟩).1
    else y
  have hfb : ∀ y, bwd (fwd y) = y := by
    intro y
    by_cases hy1 : y ∈ S₁
    · have hm : (e₁ ⟨y, hy1⟩).1 ∈ S₂ := (e₁ ⟨y, hy1⟩).2
      simp only [fwd, bwd, dif_pos hy1, dif_pos hm, Subtype.coe_eta, Equiv.symm_apply_apply]
    · by_cases hy2 : y ∈ U \ S₁
      · have hm : (e₂ ⟨y, hy2⟩).1 ∈ U \ S₂ := (e₂ ⟨y, hy2⟩).2
        have hm' : (e₂ ⟨y, hy2⟩).1 ∉ S₂ := (Finset.mem_sdiff.mp hm).2
        simp only [fwd, bwd, dif_neg hy1, dif_pos hy2, dif_neg hm', dif_pos hm,
          Subtype.coe_eta, Equiv.symm_apply_apply]
      · have hyU : y ∉ U := fun hU => hy2 (Finset.mem_sdiff.mpr ⟨hU, hy1⟩)
        have hny2 : y ∉ S₂ := fun hS2 => hyU (h2 hS2)
        have hny3 : y ∉ U \ S₂ := fun h => hyU (Finset.mem_sdiff.mp h).1
        simp only [fwd, bwd, dif_neg hy1, dif_neg hy2, dif_neg hny2, dif_neg hny3]
  have hbf : ∀ y, fwd (bwd y) = y := by
    intro y
    by_cases hy1 : y ∈ S₂
    · have hm : (e₁.symm ⟨y, hy1⟩).1 ∈ S₁ := (e₁.symm ⟨y, hy1⟩).2
      simp only [bwd, fwd, dif_pos hy1, dif_pos hm, Subtype.coe_eta, Equiv.apply_symm_apply]
    · by_cases hy2 : y ∈ U \ S₂
      · have hm : (e₂.symm ⟨y, hy2⟩).1 ∈ U \ S₁ := (e₂.symm ⟨y, hy2⟩).2
        have hm' : (e₂.symm ⟨y, hy2⟩).1 ∉ S₁ := (Finset.mem_sdiff.mp hm).2
        simp only [bwd, fwd, dif_neg hy1, dif_pos hy2, dif_neg hm', dif_pos hm,
          Subtype.coe_eta, Equiv.apply_symm_apply]
      · have hyU : y ∉ U := fun hU => hy2 (Finset.mem_sdiff.mpr ⟨hU, hy1⟩)
        have hny1 : y ∉ S₁ := fun hS1 => hyU (h1 hS1)
        have hny3 : y ∉ U \ S₁ := fun h => hyU (Finset.mem_sdiff.mp h).1
        simp only [bwd, fwd, dif_neg hy1, dif_neg hy2, dif_neg hny1, dif_neg hny3]
  refine ⟨⟨fwd, bwd, hfb, hbf⟩, ?_, ?_⟩
  · intro y hyU
    have hy1 : y ∉ S₁ := fun h => hyU (h1 h)
    have hy2 : y ∉ U \ S₁ := fun h => hyU (Finset.mem_sdiff.mp h).1
    show fwd y = y
    simp only [fwd, dif_neg hy1, dif_neg hy2]
  · ext y
    simp only [Finset.mem_image, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [fwd, dif_pos hx]
      exact (e₁ ⟨x, hx⟩).2
    · intro hy
      refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
      simp only [fwd, dif_pos (e₁.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]

def edgeInd {n : ℕ} (F : Finset (Finset (Fin n))) (e : Finset (Fin n))
    (f : Equiv.Perm (Fin n)) : ℝ :=
  if e.image f ∈ F then 1 else 0

def edgeZ {n : ℕ} (F : Finset (Finset (Fin n))) (e : Finset (Fin n))
    (a : ℕ) (f : Equiv.Perm (Fin n)) : ℕ :=
  let eL := e.filter (fun i => i.1 < a)
  let eR := e.filter (fun i => a ≤ i.1)
  ((availSet n a f).powersetCard eR.card).filter
    (fun T => (eL.image f ∪ T) ∈ F) |>.card

lemma condExp_edgeInd_eq {n a : ℕ} (ha : a ≤ n)
    (F : Finset (Finset (Fin n))) (e : Finset (Fin n)) (f : Equiv.Perm (Fin n)) :
    let eR := e.filter (fun i => a ≤ i.1)
    condExp n a (edgeInd F e) f = (edgeZ F e a f : ℝ) / ((n - a).choose eR.card : ℝ) := by
  intro eR
  set eL := e.filter (fun i => i.1 < a)
  set U := availSet n a f
  set P := prefixSet n a f
  set W := U.powersetCard eR.card
  let Φ : Equiv.Perm (Fin n) → Finset (Fin n) := fun g => eR.image g
  have hΦ_maps : ∀ g ∈ P, Φ g ∈ W := by
    intro g hg
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_image_of_injective _ g.injective⟩
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    rw [mem_availSet]
    by_contra hlt
    push Not at hlt
    have hgi : g (f.symm (g i)) = f (f.symm (g i)) := (mem_prefixSet.mp hg) _ hlt
    rw [f.apply_symm_apply] at hgi
    have heq : f.symm (g i) = i := g.injective hgi
    have hia : a ≤ i.1 := (Finset.mem_filter.mp hi).2
    rw [heq] at hlt
    omega
  have hfib_eq : ∀ T₁ ∈ W, ∀ T₂ ∈ W,
      (P.filter (fun g => Φ g = T₁)).card = (P.filter (fun g => Φ g = T₂)).card := by
    intro T₁ hT₁ T₂ hT₂
    rw [Finset.mem_powersetCard] at hT₁ hT₂
    obtain ⟨σ, hσ_fix, hσ_img⟩ := exists_perm_fixing_outside_and_mapping hT₁.1 hT₂.1
      (hT₁.2.trans hT₂.2.symm)
    refine Finset.card_bij (fun g _ => σ * g) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨?_, ?_⟩
      · rw [mem_prefixSet]
        intro i hi
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, (mem_prefixSet.mp hg.1) i hi]
        refine hσ_fix (f i) ?_
        rw [mem_availSet, f.symm_apply_apply]; omega
      · show eR.image (σ * g) = T₂
        have hcomp : eR.image (σ * g) = (eR.image g).image σ := by
          ext y; simp [Equiv.Perm.coe_mul]
        have hg2 : eR.image g = T₁ := hg.2
        rw [hcomp, hg2, hσ_img]
    · intro g₁ _ g₂ _ h
      exact mul_left_cancel h
    · intro g hg
      rw [Finset.mem_filter] at hg
      refine ⟨σ⁻¹ * g, ?_, by group⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_prefixSet]
        intro i hi
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, (mem_prefixSet.mp hg.1) i hi]
        have hfi : σ (f i) = f i := hσ_fix (f i) (by rw [mem_availSet, f.symm_apply_apply]; omega)
        exact σ.symm_apply_eq.mpr hfi.symm
      · show eR.image (σ⁻¹ * g) = T₁
        have hcomp : eR.image (σ⁻¹ * g) = (eR.image g).image (σ⁻¹ : Equiv.Perm (Fin n)) := by
          ext y; simp [Equiv.Perm.coe_mul]
        have hg2 : eR.image g = T₂ := hg.2
        rw [hcomp, hg2, ← hσ_img]
        ext x; simp
  have hT0 : Φ f ∈ W := hΦ_maps f (self_mem_prefixSet n a f)
  set c := (P.filter (fun g => Φ g = Φ f)).card
  have hP_card : P.card = W.card * c := by
    rw [Finset.card_eq_sum_card_fiberwise hΦ_maps]
    calc ∑ T ∈ W, (P.filter (fun g => Φ g = T)).card
        = ∑ _T ∈ W, c := Finset.sum_congr rfl (fun T hT => hfib_eq T hT (Φ f) hT0)
      _ = W.card * c := by simp
  have hW_card : W.card = (n - a).choose eR.card := by
    rw [Finset.card_powersetCard, availSet_card ha f]
  have hgood_split : ∀ g ∈ P, e.image g = eL.image f ∪ Φ g := by
    intro g hg
    ext y
    simp only [Finset.mem_image, Finset.mem_union, eL, eR, Φ, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hia : i.1 < a
      · exact Or.inl ⟨i, ⟨hi, hia⟩, ((mem_prefixSet.mp hg) i hia).symm⟩
      · exact Or.inr ⟨i, ⟨hi, Nat.le_of_not_lt hia⟩, rfl⟩
    · rintro (⟨i, ⟨hi, hia⟩, rfl⟩ | ⟨i, ⟨hi, _⟩, rfl⟩)
      · exact ⟨i, hi, (mem_prefixSet.mp hg) i hia⟩
      · exact ⟨i, hi, rfl⟩
  have hnum : (∑ g ∈ P, edgeInd F e g) = (edgeZ F e a f : ℝ) * (c : ℝ) := by
    have hsum_eq : ∑ g ∈ P, edgeInd F e g =
        ((P.filter (fun g : Equiv.Perm (Fin n) => e.image g ∈ F)).card : ℝ) := by
      simp [edgeInd]
    rw [hsum_eq]
    have hfilt_eq : P.filter (fun g : Equiv.Perm (Fin n) => e.image g ∈ F) =
        P.filter (fun g : Equiv.Perm (Fin n) => Φ g ∈ W.filter (fun T => eL.image f ∪ T ∈ F)) := by
      ext g
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hgP, hmem⟩
        exact ⟨hgP, hΦ_maps g hgP, hgood_split g hgP ▸ hmem⟩
      · rintro ⟨hgP, _, hmem⟩
        exact ⟨hgP, (hgood_split g hgP).symm ▸ hmem⟩
    rw [hfilt_eq]
    have hmaps' : ∀ g ∈ P.filter (fun g => Φ g ∈ W.filter (fun T => eL.image f ∪ T ∈ F)),
        Φ g ∈ W.filter (fun T => eL.image f ∪ T ∈ F) := fun _ hg => (Finset.mem_filter.mp hg).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps']
    have hfib' : ∀ T ∈ W.filter (fun T => eL.image f ∪ T ∈ F),
        ((P.filter (fun g => Φ g ∈ W.filter (fun T => eL.image f ∪ T ∈ F))).filter
          (fun g => Φ g = T)).card = c := by
      intro T hT
      have hEq : (P.filter (fun g => Φ g ∈ W.filter (fun T => eL.image f ∪ T ∈ F))).filter
          (fun g => Φ g = T) = P.filter (fun g => Φ g = T) := by
        ext g
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hgP, _⟩, rfl⟩; exact ⟨hgP, rfl⟩
        · rintro ⟨hgP, rfl⟩; exact ⟨⟨hgP, Finset.mem_filter.mp hT⟩, rfl⟩
      rw [hEq]
      exact hfib_eq T (Finset.mem_filter.mp hT).1 (Φ f) hT0
    rw [Finset.sum_congr rfl hfib', Finset.sum_const, smul_eq_mul, Nat.cast_mul]
    rfl
  have hc_pos : (c : ℝ) ≠ 0 := by
    have : f ∈ P.filter (fun g => Φ g = Φ f) :=
      Finset.mem_filter.mpr ⟨self_mem_prefixSet n a f, rfl⟩
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨f, this⟩).ne'
  rw [condExp, hnum, hP_card, hW_card, Nat.cast_mul]
  exact mul_div_mul_right _ _ hc_pos

lemma condExp_edgeInd_zero {n k : ℕ}
    (F : Finset (Finset (Fin n))) (hF : ∀ d ∈ F, d.card = k)
    (e : Finset (Fin n)) (he : e.card = k) (f : Equiv.Perm (Fin n)) :
    condExp n 0 (edgeInd F e) f = (F.card : ℝ) / (n.choose k : ℝ) := by
  have h := condExp_edgeInd_eq (Nat.zero_le n) F e f
  dsimp only at h
  have heR : e.filter (fun i => 0 ≤ i.1) = e := by
    ext i; simp
  have heL : e.filter (fun i => i.1 < 0) = ∅ := by
    ext i; simp
  have hU : availSet n 0 f = Finset.univ := by
    ext y; simp [mem_availSet]
  have hZ : edgeZ F e 0 f = F.card := by
    simp only [edgeZ, heL, heR, hU, he, Finset.image_empty, Finset.empty_union]
    congr 1
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hF T h, h⟩⟩
  rw [h, hZ, heR, he, Nat.sub_zero]

lemma condExp_edgeInd_step_bound {n a : ℕ} (ha : a < n)
    (F : Finset (Finset (Fin n))) (e : Finset (Fin n)) (f : Equiv.Perm (Fin n)) :
    |condExp n (a + 1) (edgeInd F e) f - condExp n a (edgeInd F e) f| ≤
      if (⟨a, ha⟩ : Fin n) ∈ e then 1
      else ((e.filter (fun i => a < i.1)).card : ℝ) / ((n - a : ℕ) : ℝ) := by
  by_cases hae : (⟨a, ha⟩ : Fin n) ∈ e
  · rw [if_pos hae]
    have h01 : ∀ b, 0 ≤ condExp n b (edgeInd F e) f ∧ condExp n b (edgeInd F e) f ≤ 1 := by
      intro b
      rw [condExp]
      have hpos : (0 : ℝ) < ((prefixSet n b f).card : ℝ) :=
        Nat.cast_pos.mpr (prefixSet_nonempty n b f).card_pos
      refine ⟨div_nonneg (Finset.sum_nonneg fun g _ => by unfold edgeInd; split_ifs <;> norm_num) hpos.le,
        (div_le_one hpos).mpr ?_⟩
      calc ∑ g ∈ prefixSet n b f, edgeInd F e g
          ≤ ∑ _g ∈ prefixSet n b f, (1 : ℝ) := Finset.sum_le_sum fun g _ => by
            unfold edgeInd; split_ifs <;> norm_num
        _ = ((prefixSet n b f).card : ℝ) := by simp
    have h1 := h01 (a + 1)
    have h2 := h01 a
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [if_neg hae]
    set eR := e.filter (fun i => a < i.1)
    have heR_eq1 : e.filter (fun i => a ≤ i.1) = eR := by
      ext i
      simp only [eR, Finset.mem_filter]
      refine ⟨fun ⟨hi, hle⟩ => ⟨hi, lt_of_le_of_ne hle ?_⟩, fun ⟨hi, hlt⟩ => ⟨hi, hlt.le⟩⟩
      intro heq
      have : i = ⟨a, ha⟩ := Fin.ext heq.symm
      exact hae (this ▸ hi)
    have heR_eq2 : e.filter (fun i => a + 1 ≤ i.1) = eR := by
      ext i; simp only [eR, Finset.mem_filter]
      exact ⟨fun ⟨hi, h⟩ => ⟨hi, by omega⟩, fun ⟨hi, h⟩ => ⟨hi, by omega⟩⟩
    have heL_eq : e.filter (fun i => i.1 < a + 1) = e.filter (fun i => i.1 < a) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hlt⟩
        refine ⟨hi, lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) ?_⟩
        intro heq
        have : i = ⟨a, ha⟩ := Fin.ext heq
        exact hae (this ▸ hi)
      · rintro ⟨hi, hlt⟩
        exact ⟨hi, Nat.lt_succ_of_lt hlt⟩
    set w := eR.card
    rw [condExp_edgeInd_eq ha F e f, condExp_edgeInd_eq ha.le F e f]
    rw [heR_eq1, heR_eq2]
    rcases Nat.eq_zero_or_pos w with hw0 | hwpos
    · have heR0 : eR.card = 0 := hw0
      have hZ_eq : edgeZ F e (a + 1) f = edgeZ F e a f := by
        unfold edgeZ
        dsimp only
        rw [heL_eq, heR_eq1, heR_eq2, heR0, Finset.powersetCard_zero, Finset.powersetCard_zero]
      rw [hZ_eq, heR0, Nat.choose_zero_right, Nat.choose_zero_right, sub_self, abs_zero]
      positivity
    · set N := n - a
      have hN_ge : w + 1 ≤ N := by
        have hsub : eR ⊆ (Finset.univ : Finset (Fin n)).filter (fun i => a < i.1) := by
          intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        have hle := Finset.card_le_card hsub
        have hcard_gt : ((Finset.univ : Finset (Fin n)).filter (fun i => a < i.1)).card = n - (a + 1) := by
          have hEq : (Finset.univ : Finset (Fin n)).filter (fun i => a < i.1) =
              availSet n (a + 1) (Equiv.refl (Fin n)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_availSet, Equiv.refl_symm,
              Equiv.refl_apply]
            omega
          rw [hEq, availSet_card ha]
        omega
      have hN1 : n - (a + 1) = N - 1 := by omega
      rw [hN1]
      set eL := e.filter (fun i => i.1 < a)
      set Ua := availSet n a f
      set Ua1 := availSet n (a + 1) f
      set fa := f ⟨a, ha⟩
      have hfa_in : fa ∈ Ua := by rw [mem_availSet, f.symm_apply_apply]
      have hUa1_eq : Ua1 = Ua.erase fa := by
        ext y
        simp only [Finset.mem_erase, Ua1, Ua, mem_availSet, fa]
        constructor
        · intro hy
          refine ⟨?_, by omega⟩
          intro hEq
          rw [hEq, f.symm_apply_apply] at hy
          dsimp only at hy
          omega
        · rintro ⟨hne, hy⟩
          have hne' : f.symm y ≠ ⟨a, ha⟩ := fun h => hne (by rw [← h, f.apply_symm_apply])
          have : (f.symm y).1 ≠ a := fun h => hne' (Fin.ext h)
          omega
      set Z := edgeZ F e a f
      set Z' := edgeZ F e (a + 1) f
      set A := (N - 1).choose w
      set B := (N - 1).choose (w - 1)
      have hAB : A + B = N.choose w := by
        have hN_eq : N = (N - 1) + 1 := by omega
        have hw_eq : w = (w - 1) + 1 := by omega
        conv_rhs => rw [hN_eq, hw_eq, Nat.choose_succ_succ]
        rw [Nat.succ_eq_add_one, ← hw_eq, add_comm]
      have hA_pos : 0 < A := Nat.choose_pos (by omega)
      have hZ_def : Z = ((Ua.powersetCard w).filter (fun T => eL.image f ∪ T ∈ F)).card := by
        unfold Z edgeZ
        rw [heR_eq1]
      have hZ'_def : Z' = ((Ua1.powersetCard w).filter (fun T => eL.image f ∪ T ∈ F)).card := by
        unfold Z' edgeZ
        rw [heL_eq, heR_eq2]
      have hZ'_le_A : Z' ≤ A := by
        rw [hZ'_def]
        have h1 := Finset.card_filter_le (Ua1.powersetCard w) (fun T => eL.image f ∪ T ∈ F)
        rw [Finset.card_powersetCard, availSet_card ha f, hN1] at h1
        exact h1
      have hS_sub : (Ua1.powersetCard w).filter (fun T => eL.image f ∪ T ∈ F) ⊆
          (Ua.powersetCard w).filter (fun T => eL.image f ∪ T ∈ F) := by
        intro T hT
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
        exact ⟨⟨hT.1.1.trans (hUa1_eq ▸ Finset.erase_subset _ _), hT.1.2⟩, hT.2⟩
      have hZ'_le_Z : Z' ≤ Z := by
        rw [hZ'_def, hZ_def]
        exact Finset.card_le_card hS_sub
      have hdiff_le_B : Z - Z' ≤ B := by
        set Sa := (Ua.powersetCard w).filter (fun T => eL.image f ∪ T ∈ F)
        set Sa1 := (Ua1.powersetCard w).filter (fun T => eL.image f ∪ T ∈ F)
        rw [hZ_def, hZ'_def, ← Finset.card_sdiff_of_subset hS_sub]
        have hsub_ins : Sa \ Sa1 ⊆ (Ua1.powersetCard (w - 1)).image (insert fa) := by
          intro T hT
          rw [Finset.mem_sdiff] at hT
          have hT_in : T ∈ Ua.powersetCard w := (Finset.mem_filter.mp hT.1).1
          have hT_F : eL.image f ∪ T ∈ F := (Finset.mem_filter.mp hT.1).2
          have hfa_T : fa ∈ T := by
            by_contra hnot
            apply hT.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_powersetCard.mp hT_in).2⟩, hT_F⟩
            rw [hUa1_eq]
            intro y hy
            exact Finset.mem_erase.mpr ⟨fun hEq => hnot (hEq ▸ hy), (Finset.mem_powersetCard.mp hT_in).1 hy⟩
          rw [Finset.mem_image]
          refine ⟨T.erase fa, ?_, Finset.insert_erase hfa_T⟩
          rw [Finset.mem_powersetCard]
          refine ⟨?_, ?_⟩
          · rw [hUa1_eq]
            exact Finset.erase_subset_erase fa (Finset.mem_powersetCard.mp hT_in).1
          · rw [Finset.card_erase_of_mem hfa_T, (Finset.mem_powersetCard.mp hT_in).2]
        calc (Sa \ Sa1).card
            ≤ ((Ua1.powersetCard (w - 1)).image (insert fa)).card := Finset.card_le_card hsub_ins
          _ ≤ (Ua1.powersetCard (w - 1)).card := Finset.card_image_le
          _ = B := by rw [Finset.card_powersetCard, availSet_card ha f, hN1]
      have hratio : (B : ℝ) / ((A + B : ℕ) : ℝ) = (w : ℝ) / (N : ℝ) := by
        rw [hAB]
        have hid : w * N.choose w = N * B := by
          have hN_eq : N = (N - 1) + 1 := by omega
          have hw_eq : w = (w - 1) + 1 := by omega
          have hch := Nat.add_one_mul_choose_eq (N - 1) (w - 1)
          rw [← hN_eq, ← hw_eq] at hch
          change w * N.choose w = N * (N - 1).choose (w - 1)
          linarith
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hC_pos : (0 : ℝ) < (N.choose w : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        rw [div_eq_div_iff hC_pos.ne' hN_pos.ne']
        have hidR : (w : ℝ) * (N.choose w : ℝ) = (N : ℝ) * (B : ℝ) := by exact_mod_cast hid
        linarith
      have hA_posR : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_pos
      have hAB_posR : (0 : ℝ) < ((A + B : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_pos_left hA_pos B)
      have hZ'_le_AR : (Z' : ℝ) ≤ (A : ℝ) := by exact_mod_cast hZ'_le_A
      have hZ'_le_ZR : (Z' : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ'_le_Z
      have hdiff_le_BR : (Z : ℝ) - (Z' : ℝ) ≤ (B : ℝ) := by
        have : (Z - Z' : ℕ) ≤ B := hdiff_le_B
        have hR : ((Z - Z' : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub hZ'_le_Z] at hR
        exact hR
      rw [← hAB, ← hratio]
      have halg : (Z' : ℝ) / (A : ℝ) - (Z : ℝ) / ((A + B : ℕ) : ℝ) =
          ((B : ℝ) * (Z' : ℝ) - (A : ℝ) * ((Z : ℝ) - (Z' : ℝ))) / ((A : ℝ) * ((A + B : ℕ) : ℝ)) := by
        have : ((A + B : ℕ) : ℝ) = (A : ℝ) + (B : ℝ) := by push_cast; rfl
        field_simp [hA_posR.ne', hAB_posR.ne']
        rw [this]; ring
      rw [halg, abs_le]
      have hden_pos : (0 : ℝ) < (A : ℝ) * ((A + B : ℕ) : ℝ) := mul_pos hA_posR hAB_posR
      have hmid_lo : -((B : ℝ) * (A : ℝ)) ≤ (B : ℝ) * (Z' : ℝ) - (A : ℝ) * ((Z : ℝ) - (Z' : ℝ)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) Z', Nat.cast_nonneg (α := ℝ) B]
      have hmid_hi : (B : ℝ) * (Z' : ℝ) - (A : ℝ) * ((Z : ℝ) - (Z' : ℝ)) ≤ (B : ℝ) * (A : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) Z', Nat.cast_nonneg (α := ℝ) B]
      constructor
      · rw [← neg_div, div_le_div_iff₀ hAB_posR hden_pos]
        have := mul_le_mul_of_nonneg_right hmid_lo hAB_posR.le
        linarith
      · rw [div_le_div_iff₀ hden_pos hAB_posR]
        have := mul_le_mul_of_nonneg_right hmid_hi hAB_posR.le
        linarith

lemma matching_step_bound {n Δ : ℕ}
    (H F : Finset (Finset (Fin n)))
    (hdeg : ∀ v : Fin n, hypDeg H v ≤ Δ)
    (a : ℕ) (ha : a < n) (f : Equiv.Perm (Fin n)) :
    let Y : Equiv.Perm (Fin n) → ℝ := fun g => ((H.filter (fun e => e.image g ∈ F)).card : ℝ)
    |condExp n (a + 1) Y f - condExp n a Y f| ≤ 2 * (Δ : ℝ) := by
  intro Y
  have hY_sum : Y = fun g => ∑ e ∈ H, edgeInd F e g := by
    ext g; simp [Y, edgeInd]
  rw [hY_sum, condExp_sum, condExp_sum, ← Finset.sum_sub_distrib]
  calc |∑ e ∈ H, (condExp n (a + 1) (edgeInd F e) f - condExp n a (edgeInd F e) f)|
      ≤ ∑ e ∈ H, |condExp n (a + 1) (edgeInd F e) f - condExp n a (edgeInd F e) f| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ H, (if (⟨a, ha⟩ : Fin n) ∈ e then (1 : ℝ)
          else ((e.filter (fun i => a < i.1)).card : ℝ) / ((n - a : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun e _ => condExp_edgeInd_step_bound ha F e f
    _ ≤ (∑ e ∈ H, if (⟨a, ha⟩ : Fin n) ∈ e then (1 : ℝ) else 0) +
        (∑ e ∈ H, ((e.filter (fun i => a < i.1)).card : ℝ) / ((n - a : ℕ) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e _ => ?_
        split_ifs
        · linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (e.filter (fun i => a < i.1)).card)
            (Nat.cast_nonneg (α := ℝ) (n - a))]
        · linarith
    _ ≤ (Δ : ℝ) + (Δ : ℝ) := by
        refine add_le_add ?_ ?_
        · have h1 : (∑ e ∈ H, if (⟨a, ha⟩ : Fin n) ∈ e then (1 : ℝ) else 0) =
              (hypDeg H ⟨a, ha⟩ : ℝ) := by simp [hypDeg]
          rw [h1]
          exact_mod_cast hdeg ⟨a, ha⟩
        · rw [← Finset.sum_div]
          have hN_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - a)
          rw [div_le_iff₀ hN_pos]
          have hdbl : ∑ e ∈ H, (e.filter (fun i => a < i.1)).card =
              ∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun i => a < i.1), hypDeg H v := by
            simp only [hypDeg, Finset.card_filter]
            calc ∑ e ∈ H, ∑ i ∈ e, (if a < i.1 then 1 else 0)
                = ∑ e ∈ H, ∑ i : Fin n, (if i ∈ e ∧ a < i.1 then 1 else 0) := by
                  refine Finset.sum_congr rfl fun e _ => ?_
                  have hfilt_eq : (Finset.univ : Finset (Fin n)).filter (fun i => i ∈ e ∧ a < i.1) =
                      e.filter (fun i => a < i.1) := by ext i; simp
                  rw [← Finset.sum_filter, ← hfilt_eq, Finset.sum_filter]
              _ = ∑ i : Fin n, ∑ e ∈ H, (if i ∈ e ∧ a < i.1 then 1 else 0) := Finset.sum_comm
              _ = ∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun i => a < i.1),
                    ∑ e ∈ H, (if v ∈ e then 1 else 0) := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  by_cases hv : a < v.1
                  · simp [hv]
                  · simp [hv]
          have hle : ∑ e ∈ H, (e.filter (fun i => a < i.1)).card ≤ (n - a) * Δ := by
            rw [hdbl]
            calc ∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun i => a < i.1), hypDeg H v
                ≤ ∑ _v ∈ (Finset.univ : Finset (Fin n)).filter (fun i => a < i.1), Δ :=
                  Finset.sum_le_sum fun v _ => hdeg v
              _ = ((Finset.univ : Finset (Fin n)).filter (fun i => a < i.1)).card * Δ := by simp
              _ ≤ (n - a) * Δ := by
                  gcongr
                  have hsub : (Finset.univ : Finset (Fin n)).filter (fun i => a < i.1) ⊆
                      availSet n a (Equiv.refl (Fin n)) := by
                    intro v hv
                    rw [mem_availSet, Equiv.refl_symm, Equiv.refl_apply]
                    exact Nat.le_of_lt (Finset.mem_filter.mp hv).2
                  exact (Finset.card_le_card hsub).trans_eq (availSet_card ha.le _)
          have hleR : ∑ e ∈ H, ((e.filter (fun i => a < i.1)).card : ℝ) ≤
              ((n - a : ℕ) : ℝ) * (Δ : ℝ) := by
            rw [← Nat.cast_sum]; exact_mod_cast hle
          linarith
    _ = 2 * (Δ : ℝ) := by ring

lemma matching_condExp_zero {n k : ℕ}
    (H F : Finset (Finset (Fin n)))
    (hH : ∀ e ∈ H, e.card = k) (hF : ∀ d ∈ F, d.card = k)
    (f : Equiv.Perm (Fin n)) :
    condExp n 0 (fun g => ((H.filter (fun e => e.image g ∈ F)).card : ℝ)) f =
      (H.card : ℝ) * (F.card : ℝ) / (n.choose k : ℝ) := by
  have hY_sum : (fun g : Equiv.Perm (Fin n) => ((H.filter (fun e => e.image g ∈ F)).card : ℝ)) =
      fun g => ∑ e ∈ H, edgeInd F e g := by
    ext g; simp [edgeInd]
  rw [hY_sum, condExp_sum]
  calc ∑ e ∈ H, condExp n 0 (edgeInd F e) f
      = ∑ _e ∈ H, (F.card : ℝ) / (n.choose k : ℝ) :=
        Finset.sum_congr rfl fun e he => condExp_edgeInd_zero F hF e (hH e he) f
    _ = (H.card : ℝ) * (F.card : ℝ) / (n.choose k : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

theorem prove_claim_27 : claim_27 := by
  intro k n Δ hk hkn hΔ_ge lam hlam H F hH hF hdeg
  have hn : 0 < n := by omega
  have hΔ : 0 < Δ := by omega
  set Y : Equiv.Perm (Fin n) → ℝ := fun g => ((H.filter (fun e => e.image g ∈ F)).card : ℝ)
  have ht_pos : (0 : ℝ) < 2 * (Δ : ℝ) := by positivity
  have hα_nonneg : 0 ≤ lam * Real.sqrt (n : ℝ) := mul_nonneg hlam (Real.sqrt_nonneg _)
  have haz := azuma_two_sided n hn Y ht_pos hα_nonneg
    (fun a ha f => matching_step_bound H F hdeg a ha f)
  have hce0 : ∀ f, condExp n 0 Y f = (H.card : ℝ) * (F.card : ℝ) / (n.choose k : ℝ) :=
    fun f => matching_condExp_zero H F hH hF f
  simp_rw [hce0] at haz
  calc (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun f =>
        lam * Real.sqrt (n : ℝ) <
          |Y f - (H.card : ℝ) * (F.card : ℝ) / (n.choose k : ℝ)|)).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
      ≤ 2 * Real.exp (-((lam * Real.sqrt (n : ℝ)) ^ 2) / (2 * (n : ℝ) * (2 * (Δ : ℝ)) ^ 2)) := haz
    _ ≤ 2 * Real.exp (-(lam ^ 2) / (2 * (2 * (k : ℝ) + 1) ^ 2 * (Δ : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
        have h1 : -(lam ^ 2 * (n : ℝ)) / (2 * (n : ℝ) * (2 * (Δ : ℝ)) ^ 2) =
            -(lam ^ 2) / (2 * (2 : ℝ) ^ 2 * (Δ : ℝ) ^ 2) := by
          field_simp [hn_pos.ne']
        rw [h1, neg_div, neg_div, neg_le_neg_iff]
        have hden1 : (0 : ℝ) < 2 * (2 : ℝ) ^ 2 * (Δ : ℝ) ^ 2 := by positivity
        have hden2 : 2 * (2 : ℝ) ^ 2 * (Δ : ℝ) ^ 2 ≤ 2 * (2 * (k : ℝ) + 1) ^ 2 * (Δ : ℝ) ^ 2 := by
          have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h2k : (2 : ℝ) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2k (by norm_num)) (sq_nonneg _)
        exact div_le_div_of_nonneg_left (sq_nonneg lam) hden1 hden2

/-! Part 3: Ternary Sign Region Bound and Theorem 9.1 -/

noncomputable def sign3 (x : ℝ) : Fin 3 :=
  if x < 0 then 0 else if x = 0 then 1 else 2

lemma sign3_eq_iff {x y : ℝ} :
    sign3 x = sign3 y ↔ (x < 0 ↔ y < 0) ∧ (x = 0 ↔ y = 0) ∧ (0 < x ↔ 0 < y) := by
  unfold sign3
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy <;>
    simp_all [lt_asymm, ne_of_lt, ne_of_gt]

lemma sign3_convex_comb {a b t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hab : sign3 b = sign3 a) :
    sign3 ((1 - t) * a + t * b) = sign3 a := by
  have htri := sign3_eq_iff.mp hab
  rw [sign3_eq_iff]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hb : b < 0 := htri.1.mpr ha
    refine ⟨⟨fun _ => ha, fun _ => by nlinarith⟩,
            ⟨fun h0 => by nlinarith, fun h0 => by linarith⟩,
            ⟨fun hp => by nlinarith, fun hp => by linarith⟩⟩
  · have hb : b = 0 := htri.2.1.mpr rfl
    simp [hb]
  · have hb : 0 < b := htri.2.2.mpr ha
    refine ⟨⟨fun hn => by nlinarith, fun hn => by linarith⟩,
            ⟨fun h0 => by nlinarith, fun h0 => by linarith⟩,
            ⟨fun _ => ha, fun _ => by nlinarith⟩⟩

lemma sign3_mul_cancel {a b c : ℝ} (hc : c ≠ 0) (h : sign3 (a * c) = sign3 (b * c)) :
    sign3 a = sign3 b := by
  have htri := sign3_eq_iff.mp h
  rw [sign3_eq_iff]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · exact ⟨⟨fun ha => by nlinarith [htri.2.2.mp (by nlinarith)],
            fun hb => by nlinarith [htri.2.2.mpr (by nlinarith)]⟩,
           ⟨fun ha => by nlinarith [htri.2.1.mp (by nlinarith)],
            fun hb => by nlinarith [htri.2.1.mpr (by nlinarith)]⟩,
           ⟨fun ha => by nlinarith [htri.1.mp (by nlinarith)],
            fun hb => by nlinarith [htri.1.mpr (by nlinarith)]⟩⟩
  · exact ⟨⟨fun ha => by nlinarith [htri.1.mp (by nlinarith)],
            fun hb => by nlinarith [htri.1.mpr (by nlinarith)]⟩,
           ⟨fun ha => by nlinarith [htri.2.1.mp (by nlinarith)],
            fun hb => by nlinarith [htri.2.1.mpr (by nlinarith)]⟩,
           ⟨fun ha => by nlinarith [htri.2.2.mp (by nlinarith)],
            fun hb => by nlinarith [htri.2.2.mpr (by nlinarith)]⟩⟩

noncomputable def signVec {d : ℕ} (F : Finset ((Fin d → ℝ) →ᵃ[ℝ] ℝ)) (x : Fin d → ℝ) :
    ((Fin d → ℝ) →ᵃ[ℝ] ℝ) → Fin 3 :=
  fun g => if g ∈ F then sign3 (g x) else 0

lemma signVec_subset {d : ℕ} {F : Finset ((Fin d → ℝ) →ᵃ[ℝ] ℝ)}
    (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin d → ℝ) :
    signVec F x = fun h => if h ∈ F then signVec (insert g F) x h else 0 := by
  ext h
  simp only [signVec]
  by_cases hh : h ∈ F
  · simp [hh, Finset.mem_insert_of_mem hh]
  · simp [hh]

def ternaryBound (r m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (r + 1), 2 ^ j * m.choose j

lemma ternaryBound_zero_left (m : ℕ) : ternaryBound 0 m = 1 := by
  simp [ternaryBound]

lemma ternaryBound_zero_right (r : ℕ) : ternaryBound r 0 = 1 := by
  simp [ternaryBound, Finset.sum_range_succ']

lemma ternaryBound_succ_succ (r m : ℕ) :
    ternaryBound (r + 1) (m + 1) = ternaryBound (r + 1) m + 2 * ternaryBound r m := by
  simp only [ternaryBound]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, pow_zero, mul_one]
  have hterm : ∀ j ∈ Finset.range (r + 1),
      2 ^ (j + 1) * (m + 1).choose (j + 1) =
        2 ^ (j + 1) * m.choose (j + 1) + 2 * (2 ^ j * m.choose j) := by
    intro j _
    rw [Nat.choose_succ_succ, mul_add, pow_succ']
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma ternaryBound_mono_left {r₁ r₂ m : ℕ} (h : r₁ ≤ r₂) :
    ternaryBound r₁ m ≤ ternaryBound r₂ m := by
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right h 1))

lemma affine_zero_subspace {d : ℕ} (W : AffineSubspace ℝ (Fin d → ℝ))
    (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    ∃ W₀ : AffineSubspace ℝ (Fin d → ℝ),
      (W₀ : Set (Fin d → ℝ)) = (W : Set (Fin d → ℝ)) ∩ {x | g x = 0} ∧
      ((W₀ : Set (Fin d → ℝ)).Nonempty → W₀.direction = W.direction ⊓ LinearMap.ker g.linear) := by
  let H : AffineSubspace ℝ (Fin d → ℝ) := AffineSubspace.comap g (AffineSubspace.mk' (0 : ℝ) ⊥)
  have hH_carrier : (H : Set (Fin d → ℝ)) = {x | g x = 0} := by
    ext x
    simp [H, AffineSubspace.mem_comap, AffineSubspace.mem_mk']
  refine ⟨W ⊓ H, ?_, ?_⟩
  · ext x
    simp [AffineSubspace.coe_inf, hH_carrier]
  · rintro ⟨x₀, hx₀⟩
    have hx₀_inf : x₀ ∈ W ⊓ H := hx₀
    rw [AffineSubspace.direction_inf_of_mem_inf hx₀_inf]
    congr 1
    have hx₀H : x₀ ∈ H := hx₀_inf.2
    ext v
    simp only [LinearMap.mem_ker]
    rw [AffineSubspace.mem_direction_iff_eq_vsub ⟨x₀, hx₀H⟩]
    constructor
    · rintro ⟨p, hp, q, hq, rfl⟩
      have hp0 : g p = 0 := by rw [← SetLike.mem_coe, hH_carrier] at hp; exact hp
      have hq0 : g q = 0 := by rw [← SetLike.mem_coe, hH_carrier] at hq; exact hq
      have hmv := g.map_vadd q (p -ᵥ q)
      rw [vsub_vadd, hp0, hq0, vadd_eq_add, add_zero] at hmv
      exact hmv.symm
    · intro hv
      refine ⟨v + x₀, ?_, x₀, hx₀H, by simp⟩
      rw [← SetLike.mem_coe, hH_carrier]
      change g (v + x₀) = 0
      have hx₀0 : g x₀ = 0 := by rw [← SetLike.mem_coe, hH_carrier] at hx₀H; exact hx₀H
      have hmv := g.map_vadd x₀ v
      simp only [vadd_eq_add, hx₀0, add_zero] at hmv
      rw [hmv, hv]

lemma ternary_sign_card_le {d : ℕ} :
    ∀ (r : ℕ) (W : AffineSubspace ℝ (Fin d → ℝ)),
      Module.finrank ℝ W.direction ≤ r →
      ∀ (F : Finset ((Fin d → ℝ) →ᵃ[ℝ] ℝ)),
        ∃ S : Finset (((Fin d → ℝ) →ᵃ[ℝ] ℝ) → Fin 3),
          (∀ x ∈ W, signVec F x ∈ S) ∧ S.card ≤ ternaryBound r F.card := by
  intro r
  induction r with
  | zero =>
    intro W hW F
    by_cases hne : (W : Set (Fin d → ℝ)).Nonempty
    · rcases hne with ⟨w₀, hw₀⟩
      refine ⟨{signVec F w₀}, ?_, ?_⟩
      · intro x hx
        have hdir0 : W.direction = ⊥ :=
          Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
        have hsub : x -ᵥ w₀ ∈ W.direction := AffineSubspace.vsub_mem_direction hx hw₀
        rw [hdir0, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hsub
        simp [hsub]
      · simp [ternaryBound_zero_left]
    · refine ⟨∅, ?_, by simp [ternaryBound_zero_left]⟩
      intro x hx
      exact (hne ⟨x, hx⟩).elim
  | succ r ih_r =>
    intro W hW F
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨{fun _ => 0}, ?_, by simp [ternaryBound_zero_right]⟩
      intro x _
      have : signVec (∅ : Finset ((Fin d → ℝ) →ᵃ[ℝ] ℝ)) x = fun _ => 0 := by
        ext h; simp [signVec]
      simp [this]
    | @insert g F' hgF' ih_F =>
      obtain ⟨S', hS'_mem, hS'_card⟩ := ih_F
      obtain ⟨W₀, hW₀_set, hW₀_dir⟩ := affine_zero_subspace W g
      rw [Finset.card_insert_of_notMem hgF', ternaryBound_succ_succ]
      by_cases hconst : W.direction ≤ LinearMap.ker g.linear
      · -- g is constant on W
        by_cases hne : (W : Set (Fin d → ℝ)).Nonempty
        · rcases hne with ⟨w₀, hw₀⟩
          let ext0 : (((Fin d → ℝ) →ᵃ[ℝ] ℝ) → Fin 3) → (((Fin d → ℝ) →ᵃ[ℝ] ℝ) → Fin 3) :=
            fun s h => if h = g then sign3 (g w₀) else s h
          refine ⟨S'.image ext0, ?_, ?_⟩
          · intro x hx
            rw [Finset.mem_image]
            refine ⟨signVec F' x, hS'_mem x hx, ?_⟩
            funext h
            simp only [ext0, signVec]
            by_cases hhg : h = g
            · rw [hhg]
              have hgx : g x = g w₀ := by
                have hv : x -ᵥ w₀ ∈ LinearMap.ker g.linear :=
                  hconst (AffineSubspace.vsub_mem_direction hx hw₀)
                have hmv := g.map_vadd w₀ (x -ᵥ w₀)
                rw [vsub_vadd, LinearMap.mem_ker.mp hv, vadd_eq_add, zero_add] at hmv
                exact hmv
              simp [hgx]
            · simp [hhg]
          · calc (S'.image ext0).card ≤ S'.card := Finset.card_image_le
              _ ≤ ternaryBound (r + 1) F'.card := hS'_card
              _ ≤ ternaryBound (r + 1) F'.card + 2 * ternaryBound r F'.card := Nat.le_add_right _ _
        · refine ⟨∅, fun x hx => (hne ⟨x, hx⟩).elim, Nat.zero_le _⟩
      · by_cases hW₀_ne : (W₀ : Set (Fin d → ℝ)).Nonempty
        · -- W₀ has strictly smaller finrank ≤ r
          have hW₀_lt : W₀.direction < W.direction := by
            rw [hW₀_dir hW₀_ne]
            exact lt_of_le_of_ne inf_le_left (fun hEq => hconst (hEq ▸ inf_le_right))
          have hW₀_fin : Module.finrank ℝ W₀.direction ≤ r := by
            have := Submodule.finrank_lt_finrank_of_lt hW₀_lt
            omega
          obtain ⟨S₀, hS₀_mem, hS₀_card⟩ := ih_r W₀ hW₀_fin F'
          -- For each s ∈ S', if s ∉ S₀, g has constant sign on {x ∈ W | signVec F' x = s}
          let S_hit := S'.filter (fun s => s ∈ S₀)
          let S_miss := S'.filter (fun s => s ∉ S₀)
          let mkExt (c : Fin 3) (s : ((Fin d → ℝ) →ᵃ[ℝ] ℝ) → Fin 3) :
              ((Fin d → ℝ) →ᵃ[ℝ] ℝ) → Fin 3 :=
            fun h => if h = g then c else s h
          let chooseSign (s : ((Fin d → ℝ) →ᵃ[ℝ] ℝ) → Fin 3) : Fin 3 :=
            if h : ∃ x ∈ W, signVec F' x = s then sign3 (g h.choose) else 0
          let S_new :=
            (S_miss.image (fun s => mkExt (chooseSign s) s)) ∪
            ((S_hit.image (mkExt 0)) ∪ (S_hit.image (mkExt 1)) ∪ (S_hit.image (mkExt 2)))
          refine ⟨S_new, ?_, ?_⟩
          · intro x hx
            set s := signVec F' x
            have hs_in : s ∈ S' := hS'_mem x hx
            by_cases hs0 : s ∈ S₀
            · have hs_hit : s ∈ S_hit := Finset.mem_filter.mpr ⟨hs_in, hs0⟩
              have hEq : signVec (insert g F') x = mkExt (sign3 (g x)) s := by
                ext h; simp only [signVec, mkExt, s]
                by_cases hhg : h = g <;> simp [hhg]
              rw [hEq]
              apply Finset.mem_union_right
              have h3 : sign3 (g x) = 0 ∨ sign3 (g x) = 1 ∨ sign3 (g x) = 2 := by
                generalize sign3 (g x) = c
                fin_cases c <;> simp
              rcases h3 with h3 | h3 | h3 <;> rw [h3]
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs_hit))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs_hit))
              · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs_hit)
            · have hs_miss : s ∈ S_miss := Finset.mem_filter.mpr ⟨hs_in, hs0⟩
              have hex : ∃ y ∈ W, signVec F' y = s := ⟨x, hx, rfl⟩
              set y := hex.choose
              have hyW : y ∈ W := hex.choose_spec.1
              have hys : signVec F' y = s := hex.choose_spec.2
              have hsign_eq : sign3 (g x) = sign3 (g y) := by
                have hgx0 : g x ≠ 0 := fun h0 =>
                  hs0 (hS₀_mem x (by rw [← SetLike.mem_coe, hW₀_set]; exact ⟨hx, h0⟩))
                have hgy0 : g y ≠ 0 := fun h0 =>
                  hs0 (hys ▸ hS₀_mem y (by rw [← SetLike.mem_coe, hW₀_set]; exact ⟨hyW, h0⟩))
                by_contra hne_s
                -- g x and g y have opposite signs, so a convex combination lies in W₀ with signVec F' = s
                have hopp : g x * g y < 0 := by
                  rcases lt_or_gt_of_ne hgx0 with h1 | h1 <;>
                    rcases lt_or_gt_of_ne hgy0 with h2 | h2
                  · exfalso; exact hne_s (sign3_eq_iff.mpr ⟨by simp [h1, h2], by simp [hgx0, hgy0], by simp [lt_asymm h1, lt_asymm h2]⟩)
                  · exact mul_neg_of_neg_of_pos h1 h2
                  · exact mul_neg_of_pos_of_neg h1 h2
                  · exfalso; exact hne_s (sign3_eq_iff.mpr ⟨by simp [lt_asymm h1, lt_asymm h2], by simp [hgx0, hgy0], by simp [h1, h2]⟩)
                have hden : g x - g y ≠ 0 := by
                  rcases lt_or_gt_of_ne hgx0 with h1 | h1 <;>
                    rcases lt_or_gt_of_ne hgy0 with h2 | h2 <;> nlinarith
                set t := g x / (g x - g y)
                have ht0 : 0 < t := by
                  rcases lt_or_gt_of_ne hgx0 with h1 | h1 <;>
                    rcases lt_or_gt_of_ne hgy0 with h2 | h2
                  · nlinarith
                  · exact div_pos_of_neg_of_neg h1 (by linarith)
                  · exact div_pos h1 (by linarith)
                  · nlinarith
                have ht1 : t < 1 := by
                  rcases lt_or_gt_of_ne hgx0 with h1 | h1 <;>
                    rcases lt_or_gt_of_ne hgy0 with h2 | h2
                  · nlinarith
                  · rw [div_lt_one_of_neg (by linarith)]; linarith
                  · rw [div_lt_one (by linarith)]; linarith
                  · nlinarith
                set z : Fin d → ℝ := (1 - t) • x + t • y
                have hzW : z ∈ W := by
                  have := W.convex hx hyW (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
                  simpa [z] using this
                have hgz : g z = 0 := by
                  have hlm : AffineMap.lineMap x y t = z := by
                    simp [AffineMap.lineMap_apply_module, z]
                  have haff : g z = (1 - t) * g x + t * g y := by
                    rw [← hlm, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
                    ring
                  rw [haff]
                  simp only [t]
                  field_simp [hden]
                  ring
                have hz_sig : signVec F' z = s := by
                  funext h
                  simp only [signVec, s]
                  by_cases hh : h ∈ F'
                  · simp only [if_pos hh]
                    have hhs : sign3 (h y) = sign3 (h x) := by
                      have := congrFun hys h
                      simpa [signVec, s, hh] using this
                    have haff : h z = (1 - t) * h x + t * h y := by
                      have hlm : AffineMap.lineMap x y t = z := by
                        simp [AffineMap.lineMap_apply_module, z]
                      rw [← hlm, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
                      ring
                    rw [haff]
                    exact sign3_convex_comb ht0 ht1 hhs
                  · simp [hh]
                have hzW₀ : z ∈ W₀ := by rw [← SetLike.mem_coe, hW₀_set]; exact ⟨hzW, hgz⟩
                exact hs0 (hz_sig ▸ hS₀_mem z hzW₀)
              have hEq : signVec (insert g F') x = mkExt (chooseSign s) s := by
                funext h; simp only [signVec, mkExt, s]
                by_cases hhg : h = g
                · rw [hhg]
                  simp only [Finset.mem_insert_self, ↓reduceIte]
                  change sign3 (g x) = chooseSign s
                  dsimp only [chooseSign]
                  rw [dif_pos hex]
                  exact hsign_eq
                · simp [hhg]
              rw [hEq]
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs_miss)
          · have hpart : S_miss.card + S_hit.card = S'.card := by
              have hdisj : Disjoint S_miss S_hit :=
                Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
              have hunion : S_miss ∪ S_hit = S' := by
                ext s; simp [S_miss, S_hit]; tauto
              rw [← Finset.card_union_of_disjoint hdisj, hunion]
            have hhit_le : S_hit.card ≤ S₀.card := by
              refine Finset.card_le_card fun s hs => (Finset.mem_filter.mp hs).2
            calc S_new.card
                ≤ (S_miss.image (fun s => mkExt (chooseSign s) s)).card +
                  ((S_hit.image (mkExt 0)) ∪ (S_hit.image (mkExt 1)) ∪ (S_hit.image (mkExt 2))).card :=
                    Finset.card_union_le _ _
              _ ≤ S_miss.card + ((S_hit.image (mkExt 0)).card + (S_hit.image (mkExt 1)).card +
                  (S_hit.image (mkExt 2)).card) := by
                    have h1 := Finset.card_image_le (s := S_miss) (f := fun s => mkExt (chooseSign s) s)
                    have h2a := Finset.card_union_le
                      (S_hit.image (mkExt 0) ∪ S_hit.image (mkExt 1)) (S_hit.image (mkExt 2))
                    have h2b := Finset.card_union_le (S_hit.image (mkExt 0)) (S_hit.image (mkExt 1))
                    omega
              _ ≤ S_miss.card + (S_hit.card + S_hit.card + S_hit.card) := by
                    have h0 := Finset.card_image_le (s := S_hit) (f := mkExt 0)
                    have h1 := Finset.card_image_le (s := S_hit) (f := mkExt 1)
                    have h2 := Finset.card_image_le (s := S_hit) (f := mkExt 2)
                    omega
              _ = S'.card + 2 * S_hit.card := by omega
              _ ≤ ternaryBound (r + 1) F'.card + 2 * ternaryBound r F'.card := by
                    have := hhit_le.trans hS₀_card
                    omega
        · -- W₀ is empty, so g never vanishes on W, hence has constant sign on W
          by_cases hne : (W : Set (Fin d → ℝ)).Nonempty
          · rcases hne with ⟨w₀, hw₀⟩
            let ext0 : (((Fin d → ℝ) →ᵃ[ℝ] ℝ) → Fin 3) → (((Fin d → ℝ) →ᵃ[ℝ] ℝ) → Fin 3) :=
              fun s h => if h = g then sign3 (g w₀) else s h
            refine ⟨S'.image ext0, ?_, ?_⟩
            · intro x hx
              rw [Finset.mem_image]
              refine ⟨signVec F' x, hS'_mem x hx, ?_⟩
              funext h
              simp only [ext0, signVec]
              by_cases hhg : h = g
              · rw [hhg]
                simp only [Finset.mem_insert_self, ↓reduceIte]
                have hgx0 : g x ≠ 0 := fun h0 =>
                  hW₀_ne ⟨x, by rw [hW₀_set]; exact ⟨hx, h0⟩⟩
                have hgw0 : g w₀ ≠ 0 := fun h0 =>
                  hW₀_ne ⟨w₀, by rw [hW₀_set]; exact ⟨hw₀, h0⟩⟩
                by_contra hne_s
                have hden : g x - g w₀ ≠ 0 := by
                  rcases lt_or_gt_of_ne hgx0 with h1 | h1 <;>
                    rcases lt_or_gt_of_ne hgw0 with h2 | h2
                  · exfalso; exact hne_s (sign3_eq_iff.mpr ⟨by simp [h1, h2], by simp [hgx0, hgw0], by simp [lt_asymm h1, lt_asymm h2]⟩)
                  · linarith
                  · linarith
                  · exfalso; exact hne_s (sign3_eq_iff.mpr ⟨by simp [lt_asymm h1, lt_asymm h2], by simp [hgx0, hgw0], by simp [h1, h2]⟩)
                set t : ℝ := g x / (g x - g w₀)
                have ht : 0 < t ∧ t < 1 := by
                  rcases lt_or_gt_of_ne hgx0 with h1 | h1 <;>
                    rcases lt_or_gt_of_ne hgw0 with h2 | h2
                  · exfalso; exact hne_s (sign3_eq_iff.mpr ⟨by simp [h1, h2], by simp [hgx0, hgw0], by simp [lt_asymm h1, lt_asymm h2]⟩)
                  · exact ⟨div_pos_of_neg_of_neg h1 (by linarith), (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
                  · exact ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
                  · exfalso; exact hne_s (sign3_eq_iff.mpr ⟨by simp [lt_asymm h1, lt_asymm h2], by simp [hgx0, hgw0], by simp [h1, h2]⟩)
                set z := (1 - t) • x + t • w₀
                have hzW : z ∈ W := by
                  simpa [z] using W.convex hx hw₀ (by linarith : 0 ≤ 1 - t) ht.1.le (by ring)
                have hgz : g z = 0 := by
                  have hlm : AffineMap.lineMap x w₀ t = z := by
                    simp [AffineMap.lineMap_apply_module, z]
                  rw [← hlm, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
                  simp only [t]; field_simp [hden]; ring
                exact hW₀_ne ⟨z, by rw [hW₀_set]; exact ⟨hzW, hgz⟩⟩
              · simp [hhg]
            · calc (S'.image ext0).card ≤ S'.card := Finset.card_image_le
                _ ≤ ternaryBound (r + 1) F'.card := hS'_card
                _ ≤ ternaryBound (r + 1) F'.card + 2 * ternaryBound r F'.card := Nat.le_add_right _ _
          · refine ⟨∅, fun x hx => (hne ⟨x, hx⟩).elim, Nat.zero_le _⟩

lemma exists_affine_functional_for_hyperplane {d : ℕ}
    (W : AffineSubspace ℝ (Fin d → ℝ)) (T : Finset (Fin d → ℝ))
    (hT_ne : T.Nonempty) (hTW : (T : Set (Fin d → ℝ)) ⊆ (W : Set (Fin d → ℝ)))
    (hT_ind : AffineIndependent ℝ (fun p : T => (p : Fin d → ℝ)))
    (hT_card : T.card = Module.finrank ℝ W.direction) :
    ∃ g : (Fin d → ℝ) →ᵃ[ℝ] ℝ,
      (∀ t ∈ T, g t = 0) ∧
      (∀ x ∈ W, g x = 0 ↔ x ∈ affineSpan ℝ (T : Set (Fin d → ℝ))) := by
  set U := affineSpan ℝ (T : Set (Fin d → ℝ))
  have hU_le : U ≤ W := affineSpan_le.mpr hTW
  have hdir_le : U.direction ≤ W.direction := AffineSubspace.direction_le hU_le
  have hU_fin : Module.finrank ℝ U.direction = T.card - 1 := by
    have hcard_eq : Fintype.card T = (T.card - 1) + 1 := by
      simp only [Fintype.card_coe]
      have := hT_ne.card_pos
      omega
    have hfin := (affineIndependent_iff_finrank_vectorSpan_eq ℝ
      (fun p : T => (p : Fin d → ℝ)) hcard_eq).mp hT_ind
    have hrange : Set.range (fun p : T => (p : Fin d → ℝ)) = (T : Set (Fin d → ℝ)) := by
      ext x; simp
    rw [hrange] at hfin
    rw [← direction_affineSpan] at hfin
    exact hfin
  -- Pick a complement vector v ∈ W.direction \ U.direction
  have hdir_lt : U.direction < W.direction := by
    refine lt_of_le_of_ne hdir_le ?_
    intro hEq
    have hfe : Module.finrank ℝ U.direction = Module.finrank ℝ W.direction :=
      congrArg (fun M : Submodule ℝ (Fin d → ℝ) => Module.finrank ℝ M) hEq
    have hpos := hT_ne.card_pos
    omega
  obtain ⟨v, hvW, hvU⟩ : ∃ v ∈ W.direction, v ∉ U.direction := by
    by_contra h
    push Not at h
    exact hdir_lt.ne (le_antisymm hdir_le h)
  -- Extend from U.direction ⊔ span {v} to all of W.direction
  let S := U.direction ⊔ Submodule.span ℝ ({v} : Set (Fin d → ℝ))
  have hS_eq : S = W.direction := by
    have hle : S ≤ W.direction := sup_le hdir_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW))
    have hlt : U.direction < S := lt_of_le_of_ne le_sup_left (fun hEq =>
      hvU (hEq ▸ (le_sup_right : Submodule.span ℝ ({v} : Set (Fin d → ℝ)) ≤ S)
        (Submodule.mem_span_singleton_self v)))
    have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
    have hfin_le := Submodule.finrank_mono hle
    have hfin_eq : Module.finrank ℝ S = Module.finrank ℝ W.direction := by omega
    exact Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  obtain ⟨φ₀, hφ₀_ker, hφ₀_v⟩ : ∃ φ : (Fin d → ℝ) →ₗ[ℝ] ℝ,
      U.direction ≤ LinearMap.ker φ ∧ φ v = 1 := by
    let q := U.direction.mkQ
    have hqv : q v ≠ 0 := by
      intro h0
      exact hvU ((Submodule.Quotient.mk_eq_zero U.direction).mp h0)
    let b := Module.Basis.ofVectorSpace ℝ ((Fin d → ℝ) ⧸ U.direction)
    have hne : b.repr (q v) ≠ 0 := by
      intro h0
      exact hqv (b.repr.injective (by simpa using h0))
    obtain ⟨i, hi⟩ : ∃ i, b.repr (q v) i ≠ 0 := by
      by_contra h; push Not at h; exact hne (Finsupp.ext h)
    let ψ : ((Fin d → ℝ) ⧸ U.direction) →ₗ[ℝ] ℝ := (b.repr (q v) i)⁻¹ • b.coord i
    refine ⟨ψ.comp q, ?_, ?_⟩
    · intro u hu
      simp [LinearMap.mem_ker, q, (Submodule.Quotient.mk_eq_zero U.direction).mpr hu]
    · simp only [LinearMap.comp_apply, ψ, LinearMap.smul_apply, Module.Basis.coord_apply,
        smul_eq_mul]
      exact inv_mul_cancel₀ hi
  rcases hT_ne with ⟨t₀, ht₀⟩
  let g : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun x => φ₀ (x - t₀)
      linear := φ₀
      map_vadd' := fun p w => by simp [vadd_eq_add, add_sub_assoc] }
  refine ⟨g, ?_, ?_⟩
  · intro t ht
    have hmem : t -ᵥ t₀ ∈ U.direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ht) (subset_affineSpan ℝ _ ht₀)
    have hker := hφ₀_ker hmem
    simpa [g, vsub_eq_sub] using LinearMap.mem_ker.mp hker
  · intro x hxW
    constructor
    · intro hgx
      have hv_in_S : x -ᵥ t₀ ∈ S := by
        rw [hS_eq]
        exact AffineSubspace.vsub_mem_direction hxW (hTW ht₀)
      rcases Submodule.mem_sup.mp hv_in_S with ⟨u, hu, w, hw, huw⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      have hφ_sum : φ₀ (x -ᵥ t₀) = c := by
        rw [← huw, map_add, map_smul, LinearMap.mem_ker.mp (hφ₀_ker hu), hφ₀_v]
        simp
      have hc0 : c = 0 := by
        have : φ₀ (x -ᵥ t₀) = 0 := by simpa [g, vsub_eq_sub] using hgx
        linarith
      rw [hc0, zero_smul, add_zero] at huw
      have hxU : x -ᵥ t₀ ∈ U.direction := huw ▸ hu
      have := AffineSubspace.vadd_mem_of_mem_direction hxU (subset_affineSpan ℝ _ ht₀)
      simpa [vsub_vadd] using this
    · intro hxU
      have hmem : x -ᵥ t₀ ∈ U.direction :=
        AffineSubspace.vsub_mem_direction hxU (subset_affineSpan ℝ _ ht₀)
      simpa [g, vsub_eq_sub] using LinearMap.mem_ker.mp (hφ₀_ker hmem)

lemma extend_affineIndependent_in_finset {d : ℕ} (P U : Finset (Fin d → ℝ))
    (hUP : U ⊆ P) (hU : AffineIndependent ℝ (fun p : U => (p : Fin d → ℝ))) :
    ∃ B : Finset (Fin d → ℝ),
      U ⊆ B ∧ B ⊆ P ∧
      AffineIndependent ℝ (fun p : B => (p : Fin d → ℝ)) ∧
      affineSpan ℝ (B : Set (Fin d → ℝ)) = affineSpan ℝ (P : Set (Fin d → ℝ)) := by
  -- Strong induction on (P \ U).card
  suffices ∀ m (U : Finset (Fin d → ℝ)), (P \ U).card ≤ m → U ⊆ P →
      AffineIndependent ℝ (fun p : U => (p : Fin d → ℝ)) →
      ∃ B : Finset (Fin d → ℝ),
        U ⊆ B ∧ B ⊆ P ∧
        AffineIndependent ℝ (fun p : B => (p : Fin d → ℝ)) ∧
        affineSpan ℝ (B : Set (Fin d → ℝ)) = affineSpan ℝ (P : Set (Fin d → ℝ)) by
    exact this (P \ U).card U (le_refl _) hUP hU
  intro m
  induction m with
  | zero =>
    intro U hm hUP hU
    have hEq : U = P := by
      have h0 : P \ U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
      exact Finset.Subset.antisymm hUP (Finset.sdiff_eq_empty_iff_subset.mp h0)
    exact ⟨U, Finset.Subset.rfl, hUP, hU, by rw [hEq]⟩
  | succ m ih =>
    intro U hm hUP hU
    by_cases hall : ∀ p ∈ P, p ∈ affineSpan ℝ (U : Set (Fin d → ℝ))
    · refine ⟨U, Finset.Subset.rfl, hUP, hU, le_antisymm (affineSpan_mono ℝ hUP) (affineSpan_le.mpr hall)⟩
    · push Not at hall
      rcases hall with ⟨p, hpP, hpU⟩
      have hp_notU : p ∉ U := fun h => hpU (subset_affineSpan ℝ _ h)
      set U' := insert p U
      have hU'_ind : AffineIndependent ℝ (fun q : U' => (q : Fin d → ℝ)) := by
        have h1 : AffineIndepOn ℝ id (insert p (U : Set (Fin d → ℝ))) :=
          AffineIndepOn.id_insert (k := ℝ) (s := (U : Set (Fin d → ℝ))) (q := p) hU hpU
        have hEq : (insert p (U : Set (Fin d → ℝ))) = (U' : Set (Fin d → ℝ)) := by simp [U']
        rw [hEq] at h1
        exact h1
      have hcard' : (P \ U').card ≤ m := by
        have hlt : (P \ U').card < (P \ U).card := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert p U))]
          exact ⟨p, Finset.mem_sdiff.mpr ⟨hpP, hp_notU⟩, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self p U)⟩
        omega
      obtain ⟨B, hU'B, hBP, hB_ind, hB_span⟩ := ih U' hcard' (Finset.insert_subset hpP hUP) hU'_ind
      exact ⟨B, (Finset.subset_insert p U).trans hU'B, hBP, hB_ind, hB_span⟩

lemma ternaryBound_choose_le_pow {r n : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) :
    ternaryBound r (n.choose r) ≤ n ^ (r ^ 2) := by
  set m := n.choose r
  have hm2 : 2 * m ≤ n ^ r := by
    have hfac : m * r.factorial ≤ n ^ r := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n r
    have hr2 : 2 ≤ r.factorial := by
      have : Nat.factorial 2 ≤ r.factorial := Nat.factorial_le hr
      simpa using this
    calc 2 * m = m * 2 := mul_comm _ _
      _ ≤ m * r.factorial := Nat.mul_le_mul_left m hr2
      _ ≤ n ^ r := hfac
  have hterm_le : ∀ j : ℕ, 2 ^ j * m.choose j * j.factorial ≤ n ^ (r * j) := by
    intro j
    calc 2 ^ j * m.choose j * j.factorial
        = 2 ^ j * (m.choose j * j.factorial) := by ring
      _ ≤ 2 ^ j * m ^ j := by
          gcongr
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow m j
      _ = (2 * m) ^ j := by rw [mul_pow]
      _ ≤ (n ^ r) ^ j := Nat.pow_le_pow_left hm2 j
      _ = n ^ (r * j) := by rw [← pow_mul]
  have htop : 2 * (2 ^ r * m.choose r) ≤ n ^ (r ^ 2) := by
    have hr2 : 2 ≤ r.factorial := by
      have : Nat.factorial 2 ≤ r.factorial := Nat.factorial_le hr
      simpa using this
    calc 2 * (2 ^ r * m.choose r)
        = (2 ^ r * m.choose r) * 2 := mul_comm _ _
      _ ≤ (2 ^ r * m.choose r) * r.factorial := Nat.mul_le_mul_left _ hr2
      _ ≤ n ^ (r * r) := hterm_le r
      _ = n ^ (r ^ 2) := by rw [sq]
  have hlow : 2 * (∑ j ∈ Finset.range r, 2 ^ j * m.choose j) ≤ n ^ (r ^ 2) := by
    have hle_pow : ∑ j ∈ Finset.range r, 2 ^ j * m.choose j ≤
        ∑ j ∈ Finset.range r, (n ^ r) ^ j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := hterm_le j
      have hf1 : 1 ≤ j.factorial := Nat.factorial_pos j
      calc 2 ^ j * m.choose j
          ≤ 2 ^ j * m.choose j * j.factorial := Nat.le_mul_of_pos_right _ hf1
        _ ≤ n ^ (r * j) := h1
        _ = (n ^ r) ^ j := by rw [pow_mul]
    have hgeom : (n ^ r - 1) * ∑ j ∈ Finset.range r, (n ^ r) ^ j = (n ^ r) ^ r - 1 := by
      have hZ : (∑ j ∈ Finset.range r, ((n : ℤ) ^ r) ^ j) * ((n : ℤ) ^ r - 1) =
          ((n : ℤ) ^ r) ^ r - 1 := geom_sum_mul ((n : ℤ) ^ r) r
      have hnr1 : 1 ≤ n ^ r := Nat.one_le_pow r n (by omega)
      have hnr1' : 1 ≤ (n ^ r) ^ r := Nat.one_le_pow r (n ^ r) (by omega)
      zify [hnr1, hnr1']
      linarith
    have hnr_ge : 3 ≤ n ^ r := by
      calc 3 ≤ 2 ^ 2 := by norm_num
        _ ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
        _ ≤ n ^ r := Nat.pow_le_pow_right (by omega) hr
    calc 2 * (∑ j ∈ Finset.range r, 2 ^ j * m.choose j)
        ≤ 2 * (∑ j ∈ Finset.range r, (n ^ r) ^ j) := Nat.mul_le_mul_left 2 hle_pow
      _ ≤ (n ^ r - 1) * (∑ j ∈ Finset.range r, (n ^ r) ^ j) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (n ^ r) ^ r - 1 := hgeom
      _ ≤ (n ^ r) ^ r := Nat.sub_le _ _
      _ = n ^ (r ^ 2) := by rw [← pow_mul, sq]
  have hsum : ternaryBound r m = (∑ j ∈ Finset.range r, 2 ^ j * m.choose j) + 2 ^ r * m.choose r := by
    simp [ternaryBound, Finset.sum_range_succ]
  omega

lemma simplex_collections_bound {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (P : Finset (Fin d → ℝ)) (hP : P.card = n) :
    ∃ (C : Finset (Finset (Finset (Fin d → ℝ)))),
      (∀ q : Fin d → ℝ,
        (P.powersetCard (d + 1)).filter
          (fun S : Finset (Fin d → ℝ) => q ∈ convexHull ℝ (S : Set (Fin d → ℝ))) ∈ C) ∧
      C.card ≤ if d = 1 then 2 * n + 1 else n ^ (d ^ 2) := by
  let colOf (q : Fin d → ℝ) : Finset (Finset (Fin d → ℝ)) :=
    (P.powersetCard (d + 1)).filter
      (fun S : Finset (Fin d → ℝ) => q ∈ convexHull ℝ (S : Set (Fin d → ℝ)))
  set W := affineSpan ℝ (P : Set (Fin d → ℝ))
  set r := Module.finrank ℝ W.direction
  have hr_le : r ≤ d := by
    have := Submodule.finrank_le W.direction
    simpa [Module.finrank_fin_fun] using this
  -- For x ∉ W, colOf x = ∅
  have hnotW : ∀ q : Fin d → ℝ, q ∉ W → colOf q = ∅ := by
    intro q hq
    ext S
    simp only [colOf, Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false,
      not_and]
    intro hS hmem
    exact hq (convexHull_subset_affineSpan (P : Set (Fin d → ℝ))
      (convexHull_mono (by exact_mod_cast hS.1) hmem))
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · -- W is a single point (impossible for n ≥ 2, wait: P has n ≥ 2 distinct points so r ≥ 1!)
    exfalso
    have hP2 : 1 < P.card := by omega
    rcases Finset.one_lt_card.mp hP2 with ⟨p₁, hp₁, p₂, hp₂, hne⟩
    have hv : p₁ -ᵥ p₂ ∈ W.direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hp₁) (subset_affineSpan ℝ _ hp₂)
    have hbot : W.direction = ⊥ := Submodule.finrank_eq_zero.mp hr0
    rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
    exact hne hv
  -- Collect one affine functional g_T for each affinely independent r-subset T ⊆ P
  set Tset := (P.powersetCard r).filter
    (fun T : Finset (Fin d → ℝ) => AffineIndependent ℝ (fun p : T => (p : Fin d → ℝ)))
  have hfun : ∀ T ∈ Tset, ∃ g : (Fin d → ℝ) →ᵃ[ℝ] ℝ,
      (∀ t ∈ T, g t = 0) ∧
      (∀ x ∈ W, g x = 0 ↔ x ∈ affineSpan ℝ (T : Set (Fin d → ℝ))) := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    refine exists_affine_functional_for_hyperplane W T
      (Finset.card_pos.mp (by omega))
      ((Finset.coe_subset.mpr hT.1.1).trans (subset_affineSpan ℝ _)) hT.2 hT.1.2
  choose gT hgT_zero hgT_iff using hfun
  let F : Finset ((Fin d → ℝ) →ᵃ[ℝ] ℝ) := Tset.attach.image (fun T => gT T.1 T.2)
  have hF_card : F.card ≤ n.choose r := by
    calc F.card ≤ Tset.attach.card := Finset.card_image_le
      _ = Tset.card := Finset.card_attach
      _ ≤ (P.powersetCard r).card := Finset.card_filter_le _ _
      _ = n.choose r := by rw [Finset.card_powersetCard, hP]
  -- Key geometric lemma: same signVec F on W implies same colOf
  have hsame_col : ∀ x ∈ W, ∀ y ∈ W, signVec F x = signVec F y → colOf x = colOf y := by
    suffices hdir : ∀ x ∈ W, ∀ y ∈ W, signVec F x = signVec F y →
        ∀ S ⊆ P, x ∈ convexHull ℝ (S : Set (Fin d → ℝ)) → y ∈ convexHull ℝ (S : Set (Fin d → ℝ)) by
      intro x hx y hy hsig
      ext S
      simp only [colOf, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨hS, hxS⟩ => ⟨hS, hdir x hx y hy hsig S hS.1 hxS⟩,
             fun ⟨hS, hyS⟩ => ⟨hS, hdir y hy x hx hsig.symm S hS.1 hyS⟩⟩
    intro x hxW y hyW hsig S hSP hxS
    -- Apply Caratheodory to x ∈ convexHull ℝ S
    set U := Caratheodory.minCardFinsetOfMemConvexHull hxS
    have hUS : U ⊆ S := by
      have := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hxS
      exact_mod_cast this
    have hxU : x ∈ convexHull ℝ (U : Set (Fin d → ℝ)) := Caratheodory.mem_minCardFinsetOfMemConvexHull hxS
    have hU_ind : AffineIndependent ℝ (fun p : U => (p : Fin d → ℝ)) :=
      Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hxS
    -- Extend U to a full affinely independent B ⊆ P spanning W
    obtain ⟨B, hUB, hBP, hB_ind, hB_span⟩ := extend_affineIndependent_in_finset P U (hUS.trans hSP) hU_ind
    have hB_card : B.card = r + 1 := by
      have hB_ne : B.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hU0 : U = ∅ := Finset.subset_empty.mp (hemp ▸ hUB)
        rw [hU0, Finset.coe_empty, convexHull_empty] at hxU
        exact hxU
      have hcard_eq : Fintype.card B = (B.card - 1) + 1 := by
        simp only [Fintype.card_coe]; have := hB_ne.card_pos; omega
      have hfin := (affineIndependent_iff_finrank_vectorSpan_eq ℝ
        (fun p : B => (p : Fin d → ℝ)) hcard_eq).mp hB_ind
      have hrange : Set.range (fun p : B => (p : Fin d → ℝ)) = (B : Set (Fin d → ℝ)) := by
        ext z; simp
      rw [hrange, ← direction_affineSpan, hB_span] at hfin
      have hBpos := hB_ne.card_pos
      change r = B.card - 1 at hfin
      omega
    -- Express x and y as affine combinations of B
    have hxB : x ∈ affineSpan ℝ (Set.range (fun p : B => (p : Fin d → ℝ))) := by
      have hrange : Set.range (fun p : B => (p : Fin d → ℝ)) = (B : Set (Fin d → ℝ)) := by ext z; simp
      rw [hrange, hB_span]; exact hxW
    have hyB : y ∈ affineSpan ℝ (Set.range (fun p : B => (p : Fin d → ℝ))) := by
      have hrange : Set.range (fun p : B => (p : Fin d → ℝ)) = (B : Set (Fin d → ℝ)) := by ext z; simp
      rw [hrange, hB_span]; exact hyW
    obtain ⟨wx, hwx1, hwx_eq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hxB
    obtain ⟨wy, hwy1, hwy_eq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hyB
    -- Express x as convex combination of U ⊆ B and match with wx by uniqueness
    rw [convexHull_eq] at hxU
    rcases hxU with ⟨ι, s, w, z, hw0, hw1, hzU, hcomb⟩
    -- Build weights on B from (s, w, z)
    let wx' : B → ℝ := fun b => ∑ i ∈ s, if z i = b.1 then w i else 0
    have hwx'_nonneg : ∀ b : B, 0 ≤ wx' b := fun b =>
      Finset.sum_nonneg fun i hi => by split_ifs; exact hw0 i hi; exact le_refl 0
    have hwx'_zero : ∀ b : B, b.1 ∉ U → wx' b = 0 := by
      intro b hbU
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [if_neg]
      intro heq
      exact hbU (heq ▸ hzU i hi)
    have hwx'_sum : ∑ b : B, wx' b = 1 := by
      simp only [wx']
      rw [Finset.sum_comm]
      calc ∑ i ∈ s, ∑ b : B, (if z i = b.1 then w i else 0)
          = ∑ i ∈ s, w i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hziB : z i ∈ B := hUB (hzU i hi)
            rw [Finset.sum_eq_single (⟨z i, hziB⟩ : B)]
            · simp
            · intro b _ hne
              rw [if_neg]; intro heq; exact hne (Subtype.ext heq.symm)
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = 1 := hw1
    have hwx'_comb : Finset.univ.affineCombination ℝ (fun b : B => (b : Fin d → ℝ)) wx' = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwx'_sum]
      rw [← hcomb, Finset.centerMass_eq_of_sum_1 _ _ hw1]
      simp only [wx', Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hziB : z i ∈ B := hUB (hzU i hi)
      rw [Finset.sum_eq_single (⟨z i, hziB⟩ : B)]
      · simp
      · intro b _ hne
        rw [if_neg]; simp; intro heq; exact hne (Subtype.ext heq.symm)
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hwx_eq_wx' : wx = wx' :=
      (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ _).mp hB_ind
        wx wx' hwx1 hwx'_sum (hwx_eq.symm.trans hwx'_comb.symm)
    -- For every b ∈ B, compare sign3 (wx b) and sign3 (wy b) using g_{B.erase b} ∈ F
    have hwy_sign : ∀ b : B, sign3 (wx b) = sign3 (wy b) := by
      intro b
      set T := B.erase b.1
      have hT_in : T ∈ Tset := by
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨(Finset.erase_subset _ _).trans hBP, ?_⟩, ?_⟩
        · rw [Finset.card_erase_of_mem b.2, hB_card]; omega
        · refine hB_ind.comp_embedding ⟨fun p : T => ⟨p.1, Finset.mem_of_mem_erase p.2⟩, ?_⟩
          intro p q hpq
          exact Subtype.ext (congrArg (Subtype.val : B → Fin d → ℝ) hpq)
      set g := gT T hT_in
      have hgF : g ∈ F := Finset.mem_image.mpr ⟨⟨T, hT_in⟩, Finset.mem_attach _ _, rfl⟩
      have hgx : g x = wx b * g b.1 := by
        rw [hwx_eq, Finset.map_affineCombination Finset.univ (fun b : B => (b : Fin d → ℝ)) wx hwx1 g,
            Finset.affineCombination_eq_linear_combination _ _ _ hwx1]
        rw [Finset.sum_eq_single b]
        · simp [Function.comp_apply, smul_eq_mul]
        · intro b' _ hne
          have hb'T : b'.1 ∈ T := Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), b'.2⟩
          have h0 : g b'.1 = 0 := hgT_zero T hT_in b'.1 hb'T
          simp [Function.comp_apply, smul_eq_mul, h0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hgy : g y = wy b * g b.1 := by
        rw [hwy_eq, Finset.map_affineCombination Finset.univ (fun b : B => (b : Fin d → ℝ)) wy hwy1 g,
            Finset.affineCombination_eq_linear_combination _ _ _ hwy1]
        rw [Finset.sum_eq_single b]
        · simp [Function.comp_apply, smul_eq_mul]
        · intro b' _ hne
          have hb'T : b'.1 ∈ T := Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), b'.2⟩
          have h0 : g b'.1 = 0 := hgT_zero T hT_in b'.1 hb'T
          simp [Function.comp_apply, smul_eq_mul, h0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hgb_ne : g b.1 ≠ 0 := by
        intro h0
        have hb_span : b.1 ∈ affineSpan ℝ (T : Set (Fin d → ℝ)) :=
          (hgT_iff T hT_in b.1 (subset_affineSpan ℝ _ (hBP b.2))).mp h0
        have hb_not := hB_ind.notMem_affineSpan_sdiff b (Set.univ : Set B)
        have hEq_img : (fun p : B => (p : Fin d → ℝ)) '' (Set.univ \ {b} : Set B) =
            (T : Set (Fin d → ℝ)) := by
          ext z
          simp only [Set.mem_image, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and,
            T, Finset.mem_coe, Finset.mem_erase]
          constructor
          · rintro ⟨b', hne, rfl⟩
            exact ⟨fun h => hne (Subtype.ext h), b'.2⟩
          · rintro ⟨hne, hzB⟩
            exact ⟨⟨z, hzB⟩, fun h => hne (congrArg Subtype.val h), rfl⟩
        rw [hEq_img] at hb_not
        exact hb_not hb_span
      have hgsig : sign3 (g x) = sign3 (g y) := by
        have := congrFun hsig g
        simpa [signVec, hgF] using this
      rw [hgx, hgy] at hgsig
      exact sign3_mul_cancel hgb_ne hgsig
    -- Deduce wy is nonnegative and supported on U, so y ∈ convexHull ℝ U ⊆ convexHull ℝ S
    have hwy_nonneg : ∀ b : B, 0 ≤ wy b := by
      intro b
      have h1 : 0 ≤ wx b := hwx_eq_wx' ▸ hwx'_nonneg b
      have htri := sign3_eq_iff.mp (hwy_sign b)
      by_contra hlt; push Not at hlt
      linarith [htri.1.mpr hlt]
    have hwy_zero : ∀ b : B, b.1 ∉ U → wy b = 0 := by
      intro b hbU
      have h1 : wx b = 0 := hwx_eq_wx' ▸ hwx'_zero b hbU
      exact (sign3_eq_iff.mp (hwy_sign b)).2.1.mp h1
    have hyU : y ∈ convexHull ℝ (U : Set (Fin d → ℝ)) := by
      rw [convexHull_eq]
      refine ⟨B, Finset.univ.filter (fun b : B => b.1 ∈ U), wy, (fun b : B => (b : Fin d → ℝ)),
        fun b _ => hwy_nonneg b, ?_, fun b hb => (Finset.mem_filter.mp hb).2, ?_⟩
      · calc ∑ b ∈ Finset.univ.filter (fun b : B => b.1 ∈ U), wy b
            = ∑ b : B, wy b := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hnot => ?_
              exact hwy_zero b (by simpa using hnot)
          _ = 1 := hwy1
      · have hsumU : ∑ b ∈ Finset.univ.filter (fun b : B => b.1 ∈ U), wy b = 1 := by
          calc ∑ b ∈ Finset.univ.filter (fun b : B => b.1 ∈ U), wy b
              = ∑ b : B, wy b := by
                refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hnot => ?_
                exact hwy_zero b (by simpa using hnot)
            _ = 1 := hwy1
        rw [Finset.centerMass_eq_of_sum_1 _ _ hsumU, hwy_eq,
            Finset.affineCombination_eq_linear_combination _ _ _ hwy1]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hnot => ?_
        rw [hwy_zero b (by simpa using hnot), zero_smul]
    exact convexHull_mono (by exact_mod_cast hUS) hyU
  -- Obtain sign-vector set S on W via ternary_sign_card_le
  obtain ⟨S, hS_mem, hS_card⟩ := ternary_sign_card_le r W (le_refl r) F
  let colOfSign (s : ((Fin d → ℝ) →ᵃ[ℝ] ℝ) → Fin 3) : Finset (Finset (Fin d → ℝ)) :=
    if h : ∃ x ∈ W, signVec F x = s then colOf h.choose else ∅
  have hS_bound : S.card ≤ ternaryBound r (n.choose r) := by
    calc S.card ≤ ternaryBound r F.card := hS_card
      _ ≤ ternaryBound r (n.choose r) := by
          refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose j hF_card)
  by_cases hWtop : ∀ x : Fin d → ℝ, x ∈ W
  · refine ⟨S.image colOfSign, ?_, ?_⟩
    · intro q
      rw [Finset.mem_image]
      refine ⟨signVec F q, hS_mem q (hWtop q), ?_⟩
      have hex : ∃ x ∈ W, signVec F x = signVec F q := ⟨q, hWtop q, rfl⟩
      simp only [colOfSign, dif_pos hex]
      exact hsame_col hex.choose hex.choose_spec.1 q (hWtop q) hex.choose_spec.2
    · split_ifs with hd1
      · have hr1 : r = 1 := by omega
        calc (S.image colOfSign).card ≤ S.card := Finset.card_image_le
          _ ≤ ternaryBound r (n.choose r) := hS_bound
          _ = 2 * n + 1 := by
              rw [hr1]; simp [ternaryBound, Finset.sum_range_succ]; ring
      · have hd2 : 2 ≤ d := by omega
        have hr_eq : r = d := by
          have htop : W = ⊤ := eq_top_iff.mpr (fun x _ => hWtop x)
          have hdir : W.direction = ⊤ := by rw [htop, AffineSubspace.direction_top]
          change Module.finrank ℝ W.direction = d
          rw [hdir, finrank_top, Module.finrank_fin_fun]
        calc (S.image colOfSign).card ≤ S.card := Finset.card_image_le
          _ ≤ ternaryBound r (n.choose r) := hS_bound
          _ ≤ n ^ (r ^ 2) := ternaryBound_choose_le_pow (by omega) hn
          _ = n ^ (d ^ 2) := by rw [hr_eq]
  · -- W ≠ ⊤, so r < d!
    have hr_lt : r < d := by
      by_contra hge
      have hr_eq : r = d := by omega
      have hdir : W.direction = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by simpa [r, Module.finrank_fin_fun] using hr_eq)
      have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
      rcases hPne with ⟨p₀, hp₀⟩
      apply hWtop
      intro x
      have hv : x -ᵥ p₀ ∈ W.direction := hdir ▸ Submodule.mem_top
      simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ _ hp₀)
    -- If d = 1 then r < 1 contradicts hrpos; hence d ≥ 2
    have hd2 : 2 ≤ d := by omega
    refine ⟨insert ∅ (S.image colOfSign), ?_, ?_⟩
    · intro q
      by_cases hqW : q ∈ W
      · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨signVec F q, hS_mem q hqW, ?_⟩)
        have hex : ∃ x ∈ W, signVec F x = signVec F q := ⟨q, hqW, rfl⟩
        simp only [colOfSign, dif_pos hex]
        exact hsame_col hex.choose hex.choose_spec.1 q hqW hex.choose_spec.2
      · change colOf q ∈ _
        rw [hnotW q hqW]; exact Finset.mem_insert_self _ _
    · rw [if_neg (by omega : d ≠ 1)]
      have h1 : (insert ∅ (S.image colOfSign)).card ≤ S.card + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
      have hr1_le : 1 ≤ r := hrpos
      rcases eq_or_lt_of_le hr1_le with hr1 | hr2
      · -- r = 1, d ≥ 2, n ≥ 2: 2n + 2 ≤ n^4 ≤ n^(d^2)
        have hS1 : S.card ≤ 2 * n + 1 := by
          have := hS_bound
          rw [← hr1] at this
          simpa [ternaryBound, Finset.sum_range_succ, add_comm] using this
        have h2n2 : 2 * n + 2 ≤ n ^ 4 := by
          have hnn : 4 ≤ n * n := by nlinarith
          have hnnn : 4 * n ≤ n * n * n := by nlinarith
          have : n ^ 4 = n * n * n * n := by ring
          nlinarith
        have hpow : n ^ 4 ≤ n ^ (d ^ 2) :=
          Nat.pow_le_pow_right (by omega) (by nlinarith)
        omega
      · -- 2 ≤ r < d, n ≥ 2: n^(r^2) + 1 ≤ n^(d^2)
        have hSr : S.card ≤ n ^ (r ^ 2) := hS_bound.trans (ternaryBound_choose_le_pow hr2 hn)
        have hlt_exp : r ^ 2 + 1 ≤ d ^ 2 := by nlinarith
        have hpow : n ^ (r ^ 2) + 1 ≤ n ^ (d ^ 2) := by
          calc n ^ (r ^ 2) + 1
              ≤ n ^ (r ^ 2) + n ^ (r ^ 2) := Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
            _ = 2 * n ^ (r ^ 2) := by ring
            _ ≤ n * n ^ (r ^ 2) := Nat.mul_le_mul_right _ hn
            _ = n ^ (r ^ 2 + 1) := by rw [← pow_succ']
            _ ≤ n ^ (d ^ 2) := Nat.pow_le_pow_right (by omega) hlt_exp
        omega

lemma pow_div_fact_le_exp (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
  (Finset.single_le_sum (f := fun j => x ^ j / (j.factorial : ℝ))
    (fun j _ => by positivity) (Finset.self_mem_range_succ k)).trans
    (Real.sum_le_exp_of_nonneg hx (k + 1))

set_option maxHeartbeats 800000 in
theorem prove_claim_26 : claim_26 := by
  intro d Δ hd hΔ ε hε n hn_bnd H hH hnoiso hdeg P hP c hc
  -- First, show n ≥ d + 1 and H.card > 0 and c ≥ 0
  have hn_pos : 1 ≤ n := by
    have hpos : (0 : ℝ) < (512 : ℝ) * ε⁻¹ ^ 3 * (d : ℝ) ^ 9 * (Δ : ℝ) ^ 3 := by positivity
    have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hpos hn_bnd
    exact Nat.cast_pos.mp this
  have hH_ne : H.Nonempty := by
    have h1 := hnoiso ⟨0, hn_pos⟩
    obtain ⟨e, he⟩ := Finset.card_pos.mp h1
    exact ⟨e, (Finset.mem_filter.mp he).1⟩
  have hn_ge_d1 : d + 1 ≤ n := by
    rcases hH_ne with ⟨e, he⟩
    have := hH e he
    have := Finset.card_le_univ e
    simp only [Fintype.card_fin] at this
    omega
  have hc_nonneg : 0 ≤ c := by
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := P) (by omega : d + 1 ≤ P.card)
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hSne with ⟨p₀, hp₀⟩
    have h1 : (1 : ℝ) ≤ c * (n.choose (d + 1) : ℝ) := by
      have hmem : S ∈ (P.powersetCard (d + 1)).filter
          (fun S : Finset (Fin d → ℝ) => p₀ ∈ convexHull ℝ (S : Set (Fin d → ℝ))) := by
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨hS, subset_convexHull ℝ _ hp₀⟩
      have hcard1 : 1 ≤ ((P.powersetCard (d + 1)).filter
          (fun S : Finset (Fin d → ℝ) => p₀ ∈ convexHull ℝ (S : Set (Fin d → ℝ)))).card :=
        Finset.card_pos.mpr ⟨S, hmem⟩
      exact (by exact_mod_cast hcard1 : (1 : ℝ) ≤ _).trans (hc p₀)
    have hch_pos : (0 : ℝ) < (n.choose (d + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hn_ge_d1)
    by_contra hneg
    push Not at hneg
    nlinarith
  -- Fix an arbitrary bijection e₀ : Fin n ≃ P
  obtain ⟨e₀⟩ := Fintype.truncEquivOfCardEq (by simp [hP] : Fintype.card (Fin n) = Fintype.card P)
  -- Trivial case: ε ≥ 1 (then c + ε ≥ 1, every bijection works!)
  by_cases hε1 : 1 ≤ ε
  · refine ⟨e₀, fun q => ?_⟩
    calc ((H.filter _).card : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ (c + ε) * (H.card : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) H.card]
  push Not at hε1
  -- Now 0 < ε < 1, so n ≥ 512 * d^9 * Δ^3 ≥ 512
  have hn_512 : 512 ≤ n := by
    have hεi : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1.le
    have h1 : (512 : ℝ) ≤ (512 : ℝ) * ε⁻¹ ^ 3 * (d : ℝ) ^ 9 * (Δ : ℝ) ^ 3 := by
      have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hΔR : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      have hp1 : (1 : ℝ) ≤ ε⁻¹ ^ 3 := one_le_pow₀ hεi
      have hp2 : (1 : ℝ) ≤ (d : ℝ) ^ 9 := one_le_pow₀ hdR
      have hp3 : (1 : ℝ) ≤ (Δ : ℝ) ^ 3 := one_le_pow₀ hΔR
      calc (512 : ℝ) = (512 : ℝ) * 1 * 1 * 1 := by ring
        _ ≤ (512 : ℝ) * ε⁻¹ ^ 3 * (d : ℝ) ^ 9 * (Δ : ℝ) ^ 3 := by gcongr
    exact_mod_cast h1.trans hn_bnd
  -- Double counting gives (d + 1) * H.card ≥ n
  have hH_lb : (n : ℝ) ≤ ((d : ℝ) + 1) * (H.card : ℝ) := by
    have hdbl : ∑ v : Fin n, hypDeg H v = ∑ e ∈ H, e.card := by
      simp only [hypDeg, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp
    have hsum_v : n ≤ ∑ v : Fin n, hypDeg H v := by
      calc n = ∑ _v : Fin n, 1 := by simp
        _ ≤ ∑ v : Fin n, hypDeg H v := Finset.sum_le_sum fun v _ => hnoiso v
    have hsum_e : ∑ e ∈ H, e.card = H.card * (d + 1) := by
      rw [Finset.sum_congr rfl fun e he => hH e he, Finset.sum_const, smul_eq_mul]
    have : n ≤ H.card * (d + 1) := hsum_v.trans (hdbl.trans hsum_e).le
    have : (n : ℝ) ≤ (H.card : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast this
    linarith
  -- Obtain the collection C of all simplex sets induced by points q ∈ ℝ^d
  obtain ⟨C, hC_mem, hC_card⟩ := simplex_collections_bound hd (by omega) P hP
  -- Pull each S_col ∈ C back along e₀ to a hypergraph F(S_col) on Fin n
  let pullF (Scol : Finset (Finset (Fin d → ℝ))) : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard (d + 1)).filter
      (fun s => s.image (fun v => (e₀ v : Fin d → ℝ)) ∈ Scol)
  let C_valid := C.filter (fun Scol => ∃ q : Fin d → ℝ,
    Scol = (P.powersetCard (d + 1)).filter
      (fun S : Finset (Fin d → ℝ) => q ∈ convexHull ℝ (S : Set (Fin d → ℝ))))
  -- For each Scol ∈ C_valid, apply one-sided Azuma to pullF Scol
  set A : ℝ := (ε * (H.card : ℝ)) ^ 2 / (2 * (n : ℝ) * (2 * (Δ : ℝ)) ^ 2)
  have hbad_single : ∀ Scol ∈ C_valid,
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π : Equiv.Perm (Fin n) =>
        (c + ε) * (H.card : ℝ) <
          ((H.filter (fun e => e.image π ∈ pullF Scol)).card : ℝ))).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        Real.exp (-A) := by
    intro Scol hScol
    rcases (Finset.mem_filter.mp hScol).2 with ⟨q, hq_eq⟩
    set Fq := pullF Scol
    have hFq_unif : ∀ e ∈ Fq, e.card = d + 1 := fun e he =>
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    have hFq_card : (Fq.card : ℝ) ≤ c * (n.choose (d + 1) : ℝ) := by
      have hcard_eq : Fq.card = Scol.card := by
        refine Finset.card_bij (fun s _ => s.image (fun v => (e₀ v : Fin d → ℝ))) ?_ ?_ ?_
        · intro s hs; exact (Finset.mem_filter.mp hs).2
        · intro s₁ _ s₂ _ hEq
          ext v
          have hv : (e₀ v : Fin d → ℝ) ∈ s₁.image (fun v => (e₀ v : Fin d → ℝ)) ↔
              (e₀ v : Fin d → ℝ) ∈ s₂.image (fun v => (e₀ v : Fin d → ℝ)) := by rw [hEq]
          simp only [Finset.mem_image] at hv
          constructor
          · intro h1
            rcases hv.mp ⟨v, h1, rfl⟩ with ⟨w, hw2, hweq⟩
            have : w = v := e₀.injective (Subtype.ext hweq)
            exact this ▸ hw2
          · intro h2
            rcases hv.mpr ⟨v, h2, rfl⟩ with ⟨w, hw1, hweq⟩
            have : w = v := e₀.injective (Subtype.ext hweq)
            exact this ▸ hw1
        · intro S hS
          have hS_pw : S ∈ P.powersetCard (d + 1) := by
            rw [hq_eq] at hS; exact (Finset.mem_filter.mp hS).1
          rw [Finset.mem_powersetCard] at hS_pw
          let s : Finset (Fin n) := S.attach.image (fun x => e₀.symm ⟨x.1, hS_pw.1 x.2⟩)
          have hs_img : s.image (fun v => (e₀ v : Fin d → ℝ)) = S := by
            ext x
            simp only [s, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simp [hy]
            · intro hx; exact ⟨e₀.symm ⟨x, hS_pw.1 hx⟩, ⟨x, hx, rfl⟩, by simp⟩
          refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            hs_img.symm ▸ hS⟩, hs_img⟩
          have hinj : Function.Injective (fun v => (e₀ v : Fin d → ℝ)) :=
            Subtype.val_injective.comp e₀.injective
          have := Finset.card_image_of_injective s hinj
          rw [hs_img, hS_pw.2] at this
          exact this.symm
      rw [hcard_eq, hq_eq]
      exact hc q
    have hmean_le : (H.card : ℝ) * (Fq.card : ℝ) / (n.choose (d + 1) : ℝ) ≤ c * (H.card : ℝ) := by
      have hch_pos : (0 : ℝ) < (n.choose (d + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hn_ge_d1)
      rw [div_le_iff₀ hch_pos]
      have := mul_le_mul_of_nonneg_left hFq_card (Nat.cast_nonneg (α := ℝ) H.card)
      linarith
    set Y : Equiv.Perm (Fin n) → ℝ := fun π => ((H.filter (fun e => e.image π ∈ Fq)).card : ℝ)
    have hce0 : ∀ π, condExp n 0 Y π = (H.card : ℝ) * (Fq.card : ℝ) / (n.choose (d + 1) : ℝ) :=
      fun π => matching_condExp_zero H Fq hH hFq_unif π
    have hsub : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π =>
        (c + ε) * (H.card : ℝ) < Y π) ⊆
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π =>
        ε * (H.card : ℝ) < Y π - condExp n 0 Y π) := by
      intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hce0] at hπ ⊢
      linarith
    have haz := azuma_one_sided n hn_pos Y (by positivity : (0 : ℝ) < 2 * (Δ : ℝ))
      (mul_nonneg hε.le (Nat.cast_nonneg H.card))
      (fun a ha π => matching_step_bound H Fq hdeg a ha π)
    have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    calc (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π =>
          (c + ε) * (H.card : ℝ) < Y π)).card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
        ≤ (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π =>
          ε * (H.card : ℝ) < Y π - condExp n 0 Y π)).card : ℝ) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hcard_pos.le
      _ ≤ Real.exp (-((ε * (H.card : ℝ)) ^ 2) / (2 * (n : ℝ) * (2 * (Δ : ℝ)) ^ 2)) := haz
      _ = Real.exp (-A) := by simp [A, neg_div]
  -- Show C_valid.card * exp(-A) < 1 using elementary Taylor bounds on exp
  have hA_cube : 8 * (d : ℝ) ^ 12 * (n : ℝ) ≤ A ^ 3 := by
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hΔR : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hA_lb : ε ^ 2 * (n : ℝ) / (32 * (d : ℝ) ^ 2 * (Δ : ℝ) ^ 2) ≤ A := by
      have hH2 : (n : ℝ) ^ 2 / (2 * (d : ℝ)) ^ 2 ≤ (H.card : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (n : ℝ) ≤ 2 * (d : ℝ) * (H.card : ℝ) := by nlinarith
        nlinarith
      have hA_eq : A = ε ^ 2 * (H.card : ℝ) ^ 2 / (8 * (n : ℝ) * (Δ : ℝ) ^ 2) := by
        simp only [A]; ring
      rw [hA_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ε ^ 2 * (n : ℝ) ^ 2 / (2 * (d : ℝ)) ^ 2 ≤ ε ^ 2 * (H.card : ℝ) ^ 2 := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hH2 (sq_nonneg ε)
      rw [div_le_iff₀ (by positivity)] at h1
      nlinarith [sq_nonneg (Δ : ℝ)]
    have hcub : (ε ^ 2 * (n : ℝ) / (32 * (d : ℝ) ^ 2 * (Δ : ℝ) ^ 2)) ^ 3 ≤ A ^ 3 :=
      pow_le_pow_left₀ (by positivity) hA_lb 3
    have hratio : 512 * (d : ℝ) ^ 9 ≤ ε ^ 3 * (n : ℝ) / (Δ : ℝ) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hn_bnd (show (0 : ℝ) ≤ ε ^ 3 by positivity)
      have hcancel : ε ^ 3 * (512 * ε⁻¹ ^ 3 * (d : ℝ) ^ 9 * (Δ : ℝ) ^ 3) =
          512 * (d : ℝ) ^ 9 * (Δ : ℝ) ^ 3 := by
        field_simp [hε.ne']
      linarith
    have hsq : (512 * (d : ℝ) ^ 9) ^ 2 ≤ (ε ^ 3 * (n : ℝ) / (Δ : ℝ) ^ 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hratio 2
    have hlhs : (ε ^ 2 * (n : ℝ) / (32 * (d : ℝ) ^ 2 * (Δ : ℝ) ^ 2)) ^ 3 =
        (n : ℝ) / (32768 * (d : ℝ) ^ 6) * (ε ^ 3 * (n : ℝ) / (Δ : ℝ) ^ 3) ^ 2 := by
      field_simp [hΔR]
      ring
    calc 8 * (d : ℝ) ^ 12 * (n : ℝ)
        = (n : ℝ) / (32768 * (d : ℝ) ^ 6) * (512 * (d : ℝ) ^ 9) ^ 2 := by
          field_simp; ring
      _ ≤ (n : ℝ) / (32768 * (d : ℝ) ^ 6) * (ε ^ 3 * (n : ℝ) / (Δ : ℝ) ^ 3) ^ 2 := by
          gcongr
      _ = (ε ^ 2 * (n : ℝ) / (32 * (d : ℝ) ^ 2 * (Δ : ℝ) ^ 2)) ^ 3 := hlhs.symm
      _ ≤ A ^ 3 := hcub
  have hA_nonneg : 0 ≤ A := by unfold A; positivity
  have hlt_exp : (C_valid.card : ℝ) < Real.exp A := by
    have hCv_le : C_valid.card ≤ C.card := Finset.card_filter_le _ _
    have hCv_bnd : C_valid.card ≤ if d = 1 then 2 * n + 1 else n ^ (d ^ 2) :=
      hCv_le.trans hC_card
    have hn512R : (512 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_512
    by_cases hd1 : d = 1
    · rw [if_pos hd1] at hCv_bnd
      have hA3 : 8 * (n : ℝ) ≤ A ^ 3 := by simpa [hd1] using hA_cube
      have hA16 : 16 ≤ A := by
        by_contra hlt; push Not at hlt
        have : A ^ 3 < 16 ^ 3 := pow_lt_pow_left₀ hlt hA_nonneg (by norm_num)
        nlinarith
      have htaylor : A ^ 4 / ((4 : ℕ).factorial : ℝ) ≤ Real.exp A :=
        pow_div_fact_le_exp A hA_nonneg 4
      have hfac4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
      rw [hfac4] at htaylor
      have hCvR : (C_valid.card : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hCv_bnd
      have hA4 : 16 * (8 * (n : ℝ)) ≤ A ^ 4 := by
        calc 16 * (8 * (n : ℝ)) ≤ A * A ^ 3 :=
              mul_le_mul hA16 hA3 (by positivity) hA_nonneg
          _ = A ^ 4 := by ring
      linarith
    · rw [if_neg hd1] at hCv_bnd
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
      set x := A / ((d : ℝ) ^ 2 + 1)
      have hx_nonneg : 0 ≤ x := by positivity
      have hx3 : 64 * (n : ℝ) ≤ x ^ 3 := by
        have hden : ((d : ℝ) ^ 2 + 1) ^ 3 ≤ (2 * (d : ℝ) ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) 3
        have h1 : 8 * (d : ℝ) ^ 12 * (n : ℝ) / (2 * (d : ℝ) ^ 2) ^ 3 ≤
            A ^ 3 / ((d : ℝ) ^ 2 + 1) ^ 3 := by
          calc 8 * (d : ℝ) ^ 12 * (n : ℝ) / (2 * (d : ℝ) ^ 2) ^ 3
              ≤ 8 * (d : ℝ) ^ 12 * (n : ℝ) / ((d : ℝ) ^ 2 + 1) ^ 3 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            _ ≤ A ^ 3 / ((d : ℝ) ^ 2 + 1) ^ 3 :=
                div_le_div_of_nonneg_right hA_cube (by positivity)
        have h2 : 8 * (d : ℝ) ^ 12 * (n : ℝ) / (2 * (d : ℝ) ^ 2) ^ 3 = (d : ℝ) ^ 6 * (n : ℝ) := by
          field_simp; ring
        have h3 : (64 : ℝ) ≤ (d : ℝ) ^ 6 := by
          calc (64 : ℝ) = 2 ^ 6 := by norm_num
            _ ≤ (d : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hd2 6
        have h4 : A ^ 3 / ((d : ℝ) ^ 2 + 1) ^ 3 = x ^ 3 := by simp [x, div_pow]
        calc 64 * (n : ℝ) ≤ (d : ℝ) ^ 6 * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg n)
          _ = 8 * (d : ℝ) ^ 12 * (n : ℝ) / (2 * (d : ℝ) ^ 2) ^ 3 := h2.symm
          _ ≤ A ^ 3 / ((d : ℝ) ^ 2 + 1) ^ 3 := h1
          _ = x ^ 3 := h4
      have htaylor : x ^ 3 / ((3 : ℕ).factorial : ℝ) ≤ Real.exp x :=
        pow_div_fact_le_exp x hx_nonneg 3
      have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
      rw [hfac3] at htaylor
      have hn_lt_expx : (n : ℝ) < Real.exp x := by linarith
      have hpow_lt : (n : ℝ) ^ (d ^ 2) < (Real.exp x) ^ (d ^ 2) :=
        pow_lt_pow_left₀ hn_lt_expx (by positivity) (by positivity)
      have hexp_le : (Real.exp x) ^ (d ^ 2) ≤ Real.exp A := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hAx : ((d ^ 2 : ℕ) : ℝ) * x ≤ ((d : ℝ) ^ 2 + 1) * x := by
          push_cast; nlinarith
        have hEq : ((d : ℝ) ^ 2 + 1) * x = A := mul_div_cancel₀ A (by positivity)
        linarith
      have hCvR : (C_valid.card : ℝ) ≤ (n : ℝ) ^ (d ^ 2) := by exact_mod_cast hCv_bnd
      linarith
  -- Union bound over C_valid: strictly fewer than n! bad permutations exist
  set Bad := C_valid.biUnion (fun Scol =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π : Equiv.Perm (Fin n) =>
      (c + ε) * (H.card : ℝ) < ((H.filter (fun e => e.image π ∈ pullF Scol)).card : ℝ)))
  have hBad_lt : Bad.card < Fintype.card (Equiv.Perm (Fin n)) := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsum : (Bad.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) < 1 := by
      calc (Bad.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
          ≤ (∑ Scol ∈ C_valid, (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun π : Equiv.Perm (Fin n) =>
              (c + ε) * (H.card : ℝ) <
                ((H.filter (fun e => e.image π ∈ pullF Scol)).card : ℝ))).card : ℝ)) /
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
            gcongr
            rw [← Nat.cast_sum]
            exact_mod_cast Finset.card_biUnion_le
        _ = ∑ Scol ∈ C_valid, (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun π : Equiv.Perm (Fin n) =>
              (c + ε) * (H.card : ℝ) <
                ((H.filter (fun e => e.image π ∈ pullF Scol)).card : ℝ))).card : ℝ) /
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := Finset.sum_div _ _ _
        _ ≤ ∑ _Scol ∈ C_valid, Real.exp (-A) := Finset.sum_le_sum hbad_single
        _ = (C_valid.card : ℝ) * Real.exp (-A) := by simp
        _ < Real.exp A * Real.exp (-A) := by gcongr
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [div_lt_one hcard_pos] at hsum
    exact_mod_cast hsum
  -- Pick a good permutation π ∉ Bad
  have hgood_exists : ∃ π : Equiv.Perm (Fin n), π ∉ Bad := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ ⊆ Bad := fun π _ => hall π
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  rcases hgood_exists with ⟨π, hπ_good⟩
  refine ⟨π.trans e₀, fun q => ?_⟩
  set Scol := (P.powersetCard (d + 1)).filter
    (fun S : Finset (Fin d → ℝ) => q ∈ convexHull ℝ (S : Set (Fin d → ℝ)))
  have hScol_in : Scol ∈ C_valid := Finset.mem_filter.mpr ⟨hC_mem q, ⟨q, rfl⟩⟩
  have hnot_bad : ¬ ((c + ε) * (H.card : ℝ) <
      ((H.filter (fun e => e.image π ∈ pullF Scol)).card : ℝ)) := by
    intro hlt
    exact hπ_good (Finset.mem_biUnion.mpr ⟨Scol, hScol_in,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)
  push Not at hnot_bad
  have hfilt_eq : H.filter (fun e : Finset (Fin n) =>
      q ∈ convexHull ℝ ((fun v => ((π.trans e₀) v : Fin d → ℝ)) '' (e : Set (Fin n)))) =
      H.filter (fun e => e.image π ∈ pullF Scol) := by
    ext e
    have hset_eq : ((((e.image π).image (fun v => (e₀ v : Fin d → ℝ))) : Finset (Fin d → ℝ)) :
        Set (Fin d → ℝ)) =
        (fun v => ((π.trans e₀) v : Fin d → ℝ)) '' (e : Set (Fin n)) := by
      ext x
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Equiv.trans_apply]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨π v, ⟨v, hv, rfl⟩, rfl⟩
    simp only [Finset.mem_filter, pullF, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Scol]
    constructor
    · rintro ⟨heH, hqmem⟩
      have hcard_img : ((e.image π).image (fun v => (e₀ v : Fin d → ℝ))).card = d + 1 := by
        have hinj : Function.Injective (fun v : Fin n => (e₀ v : Fin d → ℝ)) :=
          Subtype.val_injective.comp e₀.injective
        rw [Finset.card_image_of_injective _ hinj,
            Finset.card_image_of_injective _ π.injective, hH e heH]
      have hsubP : (e.image π).image (fun v => (e₀ v : Fin d → ℝ)) ⊆ P := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
        exact (e₀ v).2
      exact ⟨heH, by rw [Finset.card_image_of_injective _ π.injective]; exact hH e heH,
        ⟨hsubP, hcard_img⟩, hset_eq.symm ▸ hqmem⟩
    · rintro ⟨heH, _, _, hqmem⟩
      exact ⟨heH, hset_eq ▸ hqmem⟩
  rw [hfilt_eq]
  exact hnot_bad

/-! Part 4: Compactness Blow-up Limit and Theorem 1.6 -/

lemma maxStabbed_le {V : Type*} {d : ℕ} (E : Finset (Finset V))
    (f : V → (Fin d → ℝ)) (m : ℕ)
    (hm : ∀ p : Fin d → ℝ,
      (E.filter (fun e : Finset V => p ∈ convexHull ℝ (f '' (e : Set V)))).card ≤ m) :
    maxStabbed E f ≤ m := by
  unfold maxStabbed
  refine csSup_le ⟨_, ⟨(0 : Fin d → ℝ), rfl⟩⟩ ?_
  rintro k ⟨p, rfl⟩
  exact hm p

lemma le_maxStabbed {V : Type*} {d : ℕ} (E : Finset (Finset V))
    (f : V → (Fin d → ℝ)) (p : Fin d → ℝ) :
    (E.filter (fun e : Finset V => p ∈ convexHull ℝ (f '' (e : Set V)))).card ≤ maxStabbed E f := by
  unfold maxStabbed
  refine le_csSup ⟨E.card, ?_⟩ ⟨p, rfl⟩
  rintro k ⟨q, rfl⟩
  exact Finset.card_filter_le _ _

lemma maxStabbed_le_card {V : Type*} {d : ℕ} (E : Finset (Finset V))
    (f : V → (Fin d → ℝ)) : maxStabbed E f ≤ E.card :=
  maxStabbed_le E f E.card (fun _ => Finset.card_filter_le _ _)

lemma exists_inj_fin_vec {d n : ℕ} (hd : 1 ≤ d) :
    ∃ f : Fin n → (Fin d → ℝ), Function.Injective f := by
  refine ⟨fun i j => if j.1 = 0 then (i.1 : ℝ) else 0, ?_⟩
  intro i₁ i₂ h
  have h0 := congrFun h ⟨0, hd⟩
  simp only [↓reduceIte] at h0
  exact Fin.ext (Nat.cast_injective h0)

lemma overlapNumber_le {V : Type*} {d : ℕ} (E : Finset (Finset V))
    (f : V → (Fin d → ℝ)) (hf : Function.Injective f) :
    overlapNumber d E ≤ (maxStabbed E f : ℝ) / (E.card : ℝ) := by
  unfold overlapNumber
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf, rfl⟩
  rintro r ⟨g, _, rfl⟩
  positivity

lemma overlapNumber_nonneg {d n : ℕ} (hd : 1 ≤ d) (E : Finset (Finset (Fin n))) :
    0 ≤ overlapNumber d E := by
  unfold overlapNumber
  obtain ⟨f₀, hf₀⟩ := exists_inj_fin_vec (n := n) hd
  refine le_csInf ⟨_, ⟨f₀, hf₀, rfl⟩⟩ ?_
  rintro r ⟨g, _, rfl⟩
  positivity

lemma overlapNumber_le_one {d n : ℕ} (hd : 1 ≤ d) (E : Finset (Finset (Fin n))) :
    overlapNumber d E ≤ 1 := by
  obtain ⟨f₀, hf₀⟩ := exists_inj_fin_vec (n := n) hd
  calc overlapNumber d E
      ≤ (maxStabbed E f₀ : ℝ) / (E.card : ℝ) := overlapNumber_le E f₀ hf₀
    _ ≤ 1 := by
        rcases Nat.eq_zero_or_pos E.card with h0 | hpos
        · simp [h0]
        · rw [div_le_one (Nat.cast_pos.mpr hpos)]
          exact_mod_cast maxStabbed_le_card E f₀

lemma compact_perturbation_delta {d m : ℕ} (hd : 1 ≤ d) (hm : d + 1 ≤ m)
    (g : Fin m → (Fin d → ℝ)) (hg : Function.Injective g) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ i j : Fin m, i ≠ j → 2 * δ < ‖g i - g j‖) ∧
      ∀ (p : Fin d → ℝ) (S : Finset (Finset (Fin m))),
        S ⊆ completeHypergraph d m →
        (∀ e ∈ S, ∃ g' : Fin m → (Fin d → ℝ),
          (∀ i : Fin m, ‖g' i - g i‖ < δ) ∧
          p ∈ convexHull ℝ (g' '' (e : Set (Fin m)))) →
        S.card ≤ maxStabbed (completeHypergraph d m) g := by
  set E := completeHypergraph d m
  set M := maxStabbed E g
  set Bad := E.powerset.filter (fun S => M < S.card)
  set R : ℝ := 1 + ∑ i : Fin m, ‖g i‖
  have hR_nonneg : 0 ≤ R := by
    have : 0 ≤ ∑ i : Fin m, ‖g i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  -- For each S ∈ Bad, the sum of infDists to convexHull ℝ (g '' e) has a positive min on closedBall 0 R
  have hBad_min : ∀ S ∈ Bad, ∃ δS : ℝ, 0 < δS ∧
      ∀ p ∈ Metric.closedBall (0 : Fin d → ℝ) R,
        δS ≤ ∑ e ∈ S, Metric.infDist p (convexHull ℝ (g '' (e : Set (Fin m)))) := by
    intro S hS
    have hSE : S ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hSM : M < S.card := (Finset.mem_filter.mp hS).2
    let F : (Fin d → ℝ) → ℝ :=
      fun p => ∑ e ∈ S, Metric.infDist p (convexHull ℝ (g '' (e : Set (Fin m))))
    have hF_cont : Continuous F := by
      have hgen : ∀ T : Finset (Finset (Fin m)),
          Continuous (fun p : Fin d → ℝ => ∑ e ∈ T, Metric.infDist p (convexHull ℝ (g '' (e : Set (Fin m))))) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert e T' he ih =>
          have hfun : (fun p : Fin d → ℝ => ∑ x ∈ insert e T', Metric.infDist p (convexHull ℝ (g '' (x : Set (Fin m))))) =
              fun p => Metric.infDist p (convexHull ℝ (g '' (e : Set (Fin m)))) +
                ∑ x ∈ T', Metric.infDist p (convexHull ℝ (g '' (x : Set (Fin m)))) := by
            ext p; exact Finset.sum_insert he
          rw [hfun]
          exact (Metric.continuous_infDist_pt _).add ih
      exact hgen S
    have hball_ne : (Metric.closedBall (0 : Fin d → ℝ) R).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
      (isCompact_closedBall (0 : Fin d → ℝ) R).exists_isMinOn hball_ne hF_cont.continuousOn
    have hF_pos : 0 < F p₀ := by
      have hF_nonneg : 0 ≤ F p₀ := Finset.sum_nonneg fun e _ => Metric.infDist_nonneg
      rcases eq_or_lt_of_le hF_nonneg with h0 | hpos
      · exfalso
        have hall0 : ∀ e ∈ S, Metric.infDist p₀ (convexHull ℝ (g '' (e : Set (Fin m)))) = 0 := by
          intro e he
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Metric.infDist_nonneg)).mp h0.symm e he
        have hall_mem : ∀ e ∈ S, p₀ ∈ convexHull ℝ (g '' (e : Set (Fin m))) := by
          intro e he
          have heE : e ∈ E := hSE he
          have he_ne : (g '' (e : Set (Fin m))).Nonempty := by
            have : e.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp heE).2]; omega)
            exact (Finset.coe_nonempty.mpr this).image g
          have hclosed : IsClosed (convexHull ℝ (g '' (e : Set (Fin m)))) :=
            ((e.finite_toSet.image g).isCompact_convexHull ℝ).isClosed
          exact (hclosed.mem_iff_infDist_zero (he_ne.convexHull)).mpr (hall0 e he)
        have hsub : S ⊆ E.filter (fun e => p₀ ∈ convexHull ℝ (g '' (e : Set (Fin m)))) :=
          fun e he => Finset.mem_filter.mpr ⟨hSE he, hall_mem e he⟩
        have hle := (Finset.card_le_card hsub).trans (le_maxStabbed E g p₀)
        omega
      · exact hpos
    exact ⟨F p₀, hF_pos, fun p hp => hp₀_min hp⟩
  choose δBad hδBad_pos hδBad_min using hBad_min
  -- Minimum pairwise separation of g
  set Pairs := (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => ij.1 ≠ ij.2)
  let vals : Finset ℝ :=
    {1} ∪
    Bad.attach.image (fun S => δBad S.1 S.2 / (S.1.card : ℝ)) ∪
    Pairs.image (fun ij => ‖g ij.1 - g ij.2‖ / 3)
  have hvals_ne : vals.Nonempty := ⟨1, by simp [vals]⟩
  have hvals_pos : ∀ x ∈ vals, 0 < x := by
    intro x hx
    simp only [vals, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists] at hx
    rcases hx with (rfl | ⟨S, hS, rfl⟩) | ⟨ij, hij, rfl⟩
    · norm_num
    · have hSM : M < S.card := (Finset.mem_filter.mp hS).2
      have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
      exact div_pos (hδBad_pos S hS) hScard_pos
    · have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
      have hgne : g ij.1 ≠ g ij.2 := fun h => hne (hg h)
      exact div_pos (norm_sub_pos_iff.mpr hgne) (by norm_num)
  set δ := vals.min' hvals_ne
  have hδ_pos : 0 < δ := hvals_pos δ (Finset.min'_mem vals hvals_ne)
  have hδ_le1 : δ ≤ 1 := Finset.min'_le vals 1 (by simp [vals])
  refine ⟨δ, hδ_pos, hδ_le1, ?_, ?_⟩
  · intro i j hij
    have hmem : ‖g i - g j‖ / 3 ∈ vals := by
      simp only [vals, Finset.mem_union, Finset.mem_image, Pairs, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inr ⟨(i, j), hij, rfl⟩
    have hle : δ ≤ ‖g i - g j‖ / 3 := Finset.min'_le vals _ hmem
    have hpos : 0 < ‖g i - g j‖ := norm_sub_pos_iff.mpr (fun h => hij (hg h))
    linarith
  · intro p S hSE hpert
    by_contra hgt
    push Not at hgt
    have hSBad : S ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSE, hgt⟩
    -- First show p ∈ closedBall 0 R (using any e ∈ S)
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hSne with ⟨e₀, he₀⟩
    -- Helper: if p ∈ convexHull ℝ (g' '' e) with ∀ i, ‖g' i - g i‖ < δ, then infDist p (conv (g '' e)) < δ and ‖p‖ ≤ R
    have hclose : ∀ e ∈ S,
        Metric.infDist p (convexHull ℝ (g '' (e : Set (Fin m)))) < δ ∧ ‖p‖ ≤ R := by
      intro e he
      rcases hpert e he with ⟨g', hg', hp⟩
      rw [convexHull_eq] at hp
      rcases hp with ⟨ι, s, w, z, hw0, hw1, hz, hcomb⟩
      have hidx : ∀ a ∈ s, ∃ i ∈ e, g' i = z a := by
        intro a ha
        rcases hz a ha with ⟨i, hi, hEq⟩
        exact ⟨i, hi, hEq⟩
      choose idx hidx_e hidx_eq using hidx
      let p_e : Fin d → ℝ := ∑ a ∈ s.attach, w a.1 • g (idx a.1 a.2)
      have hpe_mem : p_e ∈ convexHull ℝ (g '' (e : Set (Fin m))) := by
        have hsum1 : ∑ a : s, w a.1 = 1 := by
          rw [Finset.univ_eq_attach, Finset.sum_attach s w]; exact hw1
        rw [convexHull_eq]
        refine ⟨s, Finset.univ, fun a => w a.1, fun a => g (idx a.1 a.2),
          fun a _ => hw0 a.1 a.2, hsum1, fun a _ => ⟨idx a.1 a.2, hidx_e a.1 a.2, rfl⟩, ?_⟩
        rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
        rfl
      have hp_eq : p = ∑ a ∈ s.attach, w a.1 • g' (idx a.1 a.2) := by
        rw [← hcomb, Finset.centerMass_eq_of_sum_1 _ _ hw1]
        rw [← Finset.sum_attach s (fun a => w a • z a)]
        refine Finset.sum_congr rfl fun a _ => by rw [hidx_eq a.1 a.2]
      have hdist_lt : ‖p - p_e‖ < δ := by
        rw [hp_eq]
        have hsub : (∑ a ∈ s.attach, w a.1 • g' (idx a.1 a.2)) - p_e =
            ∑ a ∈ s.attach, w a.1 • (g' (idx a.1 a.2) - g (idx a.1 a.2)) := by
          simp only [p_e, ← Finset.sum_sub_distrib, smul_sub]
        rw [hsub]
        have hs_ne : s.attach.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hs0 : s = ∅ := by
            ext a; simp only [Finset.notMem_empty, iff_false]
            intro ha; exact Finset.notMem_empty (⟨a, ha⟩ : s) (hemp ▸ Finset.mem_attach _ _)
          rw [hs0, Finset.sum_empty] at hw1
          norm_num at hw1
        have hpos_term : ∃ a ∈ s.attach, 0 < w a.1 := by
          by_contra hall0
          push Not at hall0
          have : ∑ a ∈ s, w a = 0 := Finset.sum_eq_zero fun a ha =>
            le_antisymm (hall0 ⟨a, ha⟩ (Finset.mem_attach _ _)) (hw0 a ha)
          linarith
        rcases hpos_term with ⟨a₀, ha₀, hwa₀⟩
        calc ‖∑ a ∈ s.attach, w a.1 • (g' (idx a.1 a.2) - g (idx a.1 a.2))‖
            ≤ ∑ a ∈ s.attach, ‖w a.1 • (g' (idx a.1 a.2) - g (idx a.1 a.2))‖ := norm_sum_le _ _
          _ = ∑ a ∈ s.attach, w a.1 * ‖g' (idx a.1 a.2) - g (idx a.1 a.2)‖ := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [norm_smul, Real.norm_of_nonneg (hw0 a.1 a.2)]
          _ < ∑ a ∈ s.attach, w a.1 * δ := by
              refine Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left
                (hg' (idx a.1 a.2)).le (hw0 a.1 a.2)) ⟨a₀, ha₀, mul_lt_mul_of_pos_left
                (hg' (idx a₀.1 a₀.2)) hwa₀⟩
          _ = (∑ a ∈ s, w a) * δ := by
              rw [← Finset.sum_mul, Finset.sum_attach s w]
          _ = δ := by rw [hw1, one_mul]
      have hpe_norm : ‖p_e‖ ≤ ∑ i : Fin m, ‖g i‖ := by
        calc ‖p_e‖ ≤ ∑ a ∈ s.attach, ‖w a.1 • g (idx a.1 a.2)‖ := norm_sum_le _ _
          _ = ∑ a ∈ s.attach, w a.1 * ‖g (idx a.1 a.2)‖ := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [norm_smul, Real.norm_of_nonneg (hw0 a.1 a.2)]
          _ ≤ ∑ a ∈ s.attach, w a.1 * (∑ i : Fin m, ‖g i‖) := by
              refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun i _ => norm_nonneg (g i)) (Finset.mem_univ _)) (hw0 a.1 a.2)
          _ = (∑ a ∈ s, w a) * (∑ i : Fin m, ‖g i‖) := by
              rw [← Finset.sum_mul, Finset.sum_attach s w]
          _ = ∑ i : Fin m, ‖g i‖ := by rw [hw1, one_mul]
      have hp_norm : ‖p‖ ≤ R := by
        calc ‖p‖ = ‖(p - p_e) + p_e‖ := by abel_nf
          _ ≤ ‖p - p_e‖ + ‖p_e‖ := norm_add_le _ _
          _ ≤ δ + ∑ i : Fin m, ‖g i‖ := add_le_add hdist_lt.le hpe_norm
          _ ≤ 1 + ∑ i : Fin m, ‖g i‖ := by linarith
      refine ⟨lt_of_le_of_lt ?_ hdist_lt, hp_norm⟩
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hpe_mem
    have hp_ball : p ∈ Metric.closedBall (0 : Fin d → ℝ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hclose e₀ he₀).2
    have hsum_ge := hδBad_min S hSBad p hp_ball
    have hsum_lt : ∑ e ∈ S, Metric.infDist p (convexHull ℝ (g '' (e : Set (Fin m)))) <
        (S.card : ℝ) * δ := by
      calc ∑ e ∈ S, Metric.infDist p (convexHull ℝ (g '' (e : Set (Fin m))))
          < ∑ _e ∈ S, δ := Finset.sum_lt_sum (fun e he => (hclose e he).1.le)
            ⟨e₀, he₀, (hclose e₀ he₀).1⟩
        _ = (S.card : ℝ) * δ := by simp
    have hδ_le_S : δ ≤ δBad S hSBad / (S.card : ℝ) := by
      refine Finset.min'_le vals _ ?_
      simp only [vals, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact Or.inl (Or.inr ⟨S, hSBad, rfl⟩)
    have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod_le : (S.card : ℝ) * δ ≤ δBad S hSBad := by
      rwa [le_div_iff₀' hScard_pos] at hδ_le_S
    linarith

set_option maxHeartbeats 800000 in
lemma blowup_cComplete_bound {d m n : ℕ} (hd : 1 ≤ d) (hm : d + 1 ≤ m) (hn : d + 1 ≤ n)
    (g : Fin m → (Fin d → ℝ)) (hg : Function.Injective g) :
    let c₀ : ℝ := (maxStabbed (completeHypergraph d m) g : ℝ) / (m.choose (d + 1) : ℝ)
    cComplete d n ≤
      (c₀ + (d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ))) *
        (((n : ℝ) + (m : ℝ)) / ((n : ℝ) - (d : ℝ))) ^ (d + 1) := by
  intro c₀
  obtain ⟨δ, hδ_pos, _, hδ_sep, hδ_stab⟩ := compact_perturbation_delta hd hm g hg
  have hm_pos : 0 < m := by omega
  let cl : Fin n → Fin m := fun i => ⟨i.1 % m, Nat.mod_lt i.1 hm_pos⟩
  let e0 : Fin d → ℝ := Pi.single ⟨0, hd⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    simp [e0, Pi.norm_single]
  let f : Fin n → (Fin d → ℝ) :=
    fun i => g (cl i) + (δ * ((i.1 : ℝ) + 1) / (2 * ((n : ℝ) + 1))) • e0
  have hf_close : ∀ i : Fin n, ‖f i - g (cl i)‖ < δ := by
    intro i
    have hsub : f i - g (cl i) = (δ * ((i.1 : ℝ) + 1) / (2 * ((n : ℝ) + 1))) • e0 := by
      simp [f]
    rw [hsub, norm_smul, he0_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have hi_le : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.2
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hcl : cl i = cl j
    · have hsub : (δ * ((i.1 : ℝ) + 1) / (2 * ((n : ℝ) + 1))) • e0 =
          (δ * ((j.1 : ℝ) + 1) / (2 * ((n : ℝ) + 1))) • e0 := by
        have := congrArg (fun v => v - g (cl i)) hij
        simpa [f, hcl] using this
      have h0 := congrFun hsub ⟨0, hd⟩
      simp only [Pi.smul_apply, smul_eq_mul, e0, Pi.single_eq_same, mul_one] at h0
      have hden : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
      have h1 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := by
        have h0' : δ * ((i.1 : ℝ) + 1) = δ * ((j.1 : ℝ) + 1) := by
          have := congrArg (· * (2 * ((n : ℝ) + 1))) h0
          rwa [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at this
        exact mul_left_cancel₀ hδ_pos.ne' h0'
      have : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective this)
    · exfalso
      have hsep := hδ_sep (cl i) (cl j) hcl
      have htri : ‖g (cl i) - g (cl j)‖ ≤ ‖f i - g (cl i)‖ + ‖f j - g (cl j)‖ := by
        have heq : g (cl i) - g (cl j) = -(f i - g (cl i)) + (f j - g (cl j)) := by
          rw [hij]; abel
        rw [heq]
        calc ‖-(f i - g (cl i)) + (f j - g (cl j))‖
            ≤ ‖-(f i - g (cl i))‖ + ‖f j - g (cl j)‖ := norm_add_le _ _
          _ = ‖f i - g (cl i)‖ + ‖f j - g (cl j)‖ := by rw [norm_neg]
      linarith [hf_close i, hf_close j]
  -- Cluster size bound: |{i : Fin n | cl i = j}| ≤ n / m + 1
  have hcl_card : ∀ j : Fin m, ((Finset.univ : Finset (Fin n)).filter (fun i => cl i = j)).card ≤ n / m + 1 := by
    intro j
    let fib := (Finset.univ : Finset (Fin n)).filter (fun i => cl i = j)
    have hinj : ∀ i₁ ∈ fib, ∀ i₂ ∈ fib, i₁.1 / m = i₂.1 / m → i₁ = i₂ := by
      intro i₁ h₁ i₂ h₂ hdiv
      have hm1 : i₁.1 % m = j.1 := congrArg Fin.val (Finset.mem_filter.mp h₁).2
      have hm2 : i₂.1 % m = j.1 := congrArg Fin.val (Finset.mem_filter.mp h₂).2
      apply Fin.ext
      have hd1 := Nat.div_add_mod i₁.1 m
      have hd2 := Nat.div_add_mod i₂.1 m
      rw [hdiv] at hd1
      omega
    have hmaps : ∀ i ∈ fib, i.1 / m ∈ Finset.range (n / m + 1) := by
      intro i _
      rw [Finset.mem_range]
      have : i.1 / m ≤ n / m := Nat.div_le_div_right i.2.le
      omega
    calc fib.card ≤ (Finset.range (n / m + 1)).card :=
          Finset.card_le_card_of_injOn (fun i => i.1 / m) hmaps hinj
      _ = n / m + 1 := Finset.card_range _
  -- Bound maxStabbed (completeHypergraph d n) f
  set En := completeHypergraph d n
  set Em := completeHypergraph d m
  set M := maxStabbed Em g
  set q := n / m + 1
  have hstab_bound : ∀ p : Fin d → ℝ,
      (En.filter (fun S : Finset (Fin n) => p ∈ convexHull ℝ (f '' (S : Set (Fin n))))).card ≤
        M * q ^ (d + 1) + m * (q.choose 2) * n.choose (d - 1) := by
    intro p
    set Sp := En.filter (fun S : Finset (Fin n) => p ∈ convexHull ℝ (f '' (S : Set (Fin n))))
    set Sp_rb := Sp.filter (fun S : Finset (Fin n) => (S.image cl).card = d + 1)
    set Sp_nr := Sp.filter (fun S : Finset (Fin n) => (S.image cl).card ≠ d + 1)
    have hsplit : Sp.card = Sp_rb.card + Sp_nr.card := by
      have hdisj : Disjoint Sp_rb Sp_nr := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : Sp_rb ∪ Sp_nr = Sp := by ext S; simp [Sp_rb, Sp_nr]; tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    rw [hsplit]
    refine add_le_add ?_ ?_
    · -- Rainbow part: image under cl has size ≤ M, each fiber has size ≤ q^(d+1)
      set Im := Sp_rb.image (fun S => S.image cl)
      have hIm_sub : Im ⊆ Em := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨S, hS, rfl⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩
      have hIm_le : Im.card ≤ M := by
        refine hδ_stab p Im hIm_sub ?_
        intro e he
        rcases Finset.mem_image.mp he with ⟨S, hS, rfl⟩
        have hSp : S ∈ Sp := (Finset.mem_filter.mp hS).1
        have hpS : p ∈ convexHull ℝ (f '' (S : Set (Fin n))) := (Finset.mem_filter.mp hSp).2
        have hScard : S.card = d + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSp).1).2
        have hcl_inj_S : Set.InjOn cl (S : Set (Fin n)) := by
          have := (Finset.mem_filter.mp hS).2
          rw [← hScard] at this
          exact Finset.injOn_of_card_image_eq this
        -- Define g' : Fin m → Fin d → ℝ agreeing with f on S and g elsewhere
        let g' : Fin m → (Fin d → ℝ) := fun j =>
          if h : ∃ i ∈ S, cl i = j then f h.choose else g j
        refine ⟨g', ?_, ?_⟩
        · intro j
          simp only [g']
          split_ifs with h
          · simpa only [h.choose_spec.2] using hf_close h.choose
          · simp [hδ_pos]
        · have himg_eq : g' '' ((S.image cl : Finset (Fin m)) : Set (Fin m)) = f '' (S : Set (Fin n)) := by
            ext x
            simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
            constructor
            · rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩
              have hex : ∃ i' ∈ S, cl i' = cl i := ⟨i, hi, rfl⟩
              simp only [g', dif_pos hex]
              exact ⟨hex.choose, hex.choose_spec.1, rfl⟩
            · rintro ⟨i, hi, rfl⟩
              refine ⟨cl i, ⟨i, hi, rfl⟩, ?_⟩
              have hex : ∃ i' ∈ S, cl i' = cl i := ⟨i, hi, rfl⟩
              simp only [g', dif_pos hex]
              have : hex.choose = i := hcl_inj_S hex.choose_spec.1 hi hex.choose_spec.2
              rw [this]
          rw [himg_eq]; exact hpS
      have hfib_le : ∀ e ∈ Im, (Sp_rb.filter (fun S => S.image cl = e)).card ≤ q ^ (d + 1) := by
        intro e he
        have he_card : e.card = d + 1 := (Finset.mem_powersetCard.mp (hIm_sub he)).2
        let fib := Sp_rb.filter (fun S => S.image cl = e)
        -- Map each S ∈ fib to the function j : e ↦ unique i ∈ S with cl i = j.1
        let toFun : Finset (Fin n) → (e → Fin n) := fun S j =>
          if h : ∃ i ∈ S, cl i = j.1 then h.choose else ⟨0, by omega⟩
        let prodSet : Finset (e → Fin n) :=
          Fintype.piFinset (fun j : e => (Finset.univ : Finset (Fin n)).filter (fun i => cl i = j.1))
        have hmaps : ∀ S ∈ fib, toFun S ∈ prodSet := by
          intro S hS
          rw [Fintype.mem_piFinset]
          intro j
          have hSe : S.image cl = e := (Finset.mem_filter.mp hS).2
          have hj_in : j.1 ∈ S.image cl := hSe.symm ▸ j.2
          rcases Finset.mem_image.mp hj_in with ⟨i, hi, hij⟩
          have hex : ∃ i ∈ S, cl i = j.1 := ⟨i, hi, hij⟩
          simp only [toFun, dif_pos hex, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hex.choose_spec.2
        have hinj : ∀ S₁ ∈ fib, ∀ S₂ ∈ fib, toFun S₁ = toFun S₂ → S₁ = S₂ := by
          intro S₁ hS₁ S₂ hS₂ hEq
          have h1 : ∀ S ∈ fib, S = Finset.univ.image (toFun S) := by
            intro S hS
            have hSe : S.image cl = e := (Finset.mem_filter.mp hS).2
            have hSrb : S ∈ Sp_rb := (Finset.mem_filter.mp hS).1
            have hScard : S.card = d + 1 :=
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSrb).1).1).2
            have hcl_inj : Set.InjOn cl (S : Set (Fin n)) :=
              Finset.injOn_of_card_image_eq (by rw [hSe, he_card, hScard])
            ext i
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · intro hi
              have hcli : cl i ∈ e := hSe ▸ Finset.mem_image_of_mem cl hi
              refine ⟨⟨cl i, hcli⟩, ?_⟩
              have hex : ∃ i' ∈ S, cl i' = cl i := ⟨i, hi, rfl⟩
              simp only [toFun, dif_pos hex]
              exact hcl_inj hex.choose_spec.1 hi hex.choose_spec.2
            · rintro ⟨j, rfl⟩
              have hj_in : j.1 ∈ S.image cl := hSe.symm ▸ j.2
              rcases Finset.mem_image.mp hj_in with ⟨i', hi', hij'⟩
              have hex : ∃ i' ∈ S, cl i' = j.1 := ⟨i', hi', hij'⟩
              simp only [toFun, dif_pos hex]
              exact hex.choose_spec.1
          rw [h1 S₁ hS₁, h1 S₂ hS₂, hEq]
        calc fib.card ≤ prodSet.card := Finset.card_le_card_of_injOn toFun hmaps hinj
          _ = ∏ j : e, ((Finset.univ : Finset (Fin n)).filter (fun i => cl i = j.1)).card := by
              rw [Fintype.card_piFinset]
          _ ≤ ∏ _j : e, q := Finset.prod_le_prod' fun j _ => hcl_card j.1
          _ = q ^ (d + 1) := by simp [he_card]
      rw [Finset.card_eq_sum_card_fiberwise (f := fun S : Finset (Fin n) => S.image cl) (t := Im)
        (fun S hS => Finset.mem_image_of_mem _ hS)]
      calc ∑ e ∈ Im, (Sp_rb.filter (fun S => S.image cl = e)).card
          ≤ ∑ _e ∈ Im, q ^ (d + 1) := Finset.sum_le_sum hfib_le
        _ = Im.card * q ^ (d + 1) := by simp
        _ ≤ M * q ^ (d + 1) := Nat.mul_le_mul_right _ hIm_le
    · -- Non-rainbow part: some cluster j contains at least 2 vertices of S
      let Cj (j : Fin m) : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun i => cl i = j)
      let Big := (Finset.univ : Finset (Fin m)).biUnion (fun j =>
        ((Cj j).powersetCard 2).biUnion (fun P2 =>
          ((Finset.univ : Finset (Fin n)).powersetCard (d - 1)).image (fun R => P2 ∪ R)))
      have hsub : Sp_nr ⊆ Big := by
        intro S hS
        have hSp : S ∈ Sp := (Finset.mem_filter.mp hS).1
        have hScard : S.card = d + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSp).1).2
        have hne_card : (S.image cl).card ≠ S.card := by
          rw [hScard]; exact (Finset.mem_filter.mp hS).2
        have hnot_inj : ¬ Set.InjOn cl (S : Set (Fin n)) := fun hinj =>
          hne_card (Finset.card_image_of_injOn hinj)
        simp only [Set.InjOn, not_forall] at hnot_inj
        rcases hnot_inj with ⟨a, ha, b, hb, hcl_eq, hab⟩
        set j := cl a
        set P2 : Finset (Fin n) := {a, b}
        have hP2_sub : P2 ⊆ S := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
        have hP2_card : P2.card = 2 := Finset.card_pair hab
        have hP2_Cj : P2 ∈ (Cj j).powersetCard 2 := by
          rw [Finset.mem_powersetCard]
          refine ⟨?_, hP2_card⟩
          intro x hx
          simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl_eq.symm⟩
        set R := S \ P2
        have hR_card : R.card = d - 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hP2_sub, hScard, hP2_card]; omega
        have hPR : P2 ∪ R = S := Finset.union_sdiff_of_subset hP2_sub
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨P2, hP2_Cj, Finset.mem_image.mpr ⟨R,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR_card⟩, hPR⟩⟩⟩
      calc Sp_nr.card ≤ Big.card := Finset.card_le_card hsub
        _ ≤ ∑ j : Fin m, (((Cj j).powersetCard 2).biUnion (fun P2 =>
              ((Finset.univ : Finset (Fin n)).powersetCard (d - 1)).image (fun R => P2 ∪ R))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ j : Fin m, ∑ _P2 ∈ (Cj j).powersetCard 2,
              (((Finset.univ : Finset (Fin n)).powersetCard (d - 1)).image (fun R => _P2 ∪ R)).card :=
            Finset.sum_le_sum fun j _ => Finset.card_biUnion_le
        _ ≤ ∑ j : Fin m, ∑ _P2 ∈ (Cj j).powersetCard 2, n.choose (d - 1) := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun P2 _ => ?_
            exact Finset.card_image_le.trans_eq (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])
        _ = ∑ j : Fin m, (Cj j).card.choose 2 * n.choose (d - 1) := by
            refine Finset.sum_congr rfl fun j _ => by simp [Finset.card_powersetCard]
        _ ≤ ∑ _j : Fin m, q.choose 2 * n.choose (d - 1) :=
            Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (hcl_card j))
        _ = m * q.choose 2 * n.choose (d - 1) := by simp [mul_assoc]
  -- Convert the natural-number bound into the real ratio bound
  have hmax_le : maxStabbed En f ≤ M * q ^ (d + 1) + m * q.choose 2 * n.choose (d - 1) :=
    maxStabbed_le En f _ hstab_bound
  have hEn_card : En.card = n.choose (d + 1) := by
    simp [En, completeHypergraph, Finset.card_powersetCard]
  have hqR : (q : ℝ) ≤ ((n : ℝ) + (m : ℝ)) / (m : ℝ) := by
    have hdiv : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hm_pos)]
      exact_mod_cast Nat.div_mul_le_self n m
    have : (q : ℝ) = ((n / m : ℕ) : ℝ) + 1 := by simp [q]
    rw [this, add_div, div_self (Nat.cast_ne_zero.mpr hm_pos.ne')]
    linarith
  have hfact_choose_le : ∀ a k : ℕ, ((a.choose k : ℕ) : ℝ) * (k.factorial : ℝ) ≤ (a : ℝ) ^ k := by
    intro a k
    have : a.choose k * k.factorial ≤ a ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow a k
    exact_mod_cast this
  have hchoose_lb : ((n : ℝ) - (d : ℝ)) ^ (d + 1) ≤
      (n.choose (d + 1) : ℝ) * ((d + 1).factorial : ℝ) := by
    have hdesc : (n - d) ^ (d + 1) ≤ n.descFactorial (d + 1) := by
      have : ∀ k ≤ d + 1, (n - d) ^ k ≤ n.descFactorial k := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.descFactorial_succ, pow_succ']
          exact Nat.mul_le_mul (by omega) (ih (by omega))
      exact this (d + 1) (le_refl _)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
    have hR : ((n - d : ℕ) : ℝ) ^ (d + 1) ≤ ((d + 1).factorial : ℝ) * (n.choose (d + 1) : ℝ) := by
      exact_mod_cast hdesc
    rw [Nat.cast_sub (by omega)] at hR
    linarith
  have hfac_d1_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hch_n_pos : (0 : ℝ) < (n.choose (d + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hch_m_pos : (0 : ℝ) < (m.choose (d + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hnd_pos : (0 : ℝ) < (n : ℝ) - (d : ℝ) := by
    have : (d : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hterm1 : (M : ℝ) * (q : ℝ) ^ (d + 1) * ((d + 1).factorial : ℝ) ≤
      c₀ * ((n : ℝ) + (m : ℝ)) ^ (d + 1) := by
    have hM_eq : (M : ℝ) = c₀ * (m.choose (d + 1) : ℝ) := by
      simp only [c₀]; exact (div_mul_cancel₀ _ hch_m_pos.ne').symm
    have hqpow : (q : ℝ) ^ (d + 1) ≤ (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (d + 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hqR (d + 1)
    have hc₀_nn : 0 ≤ c₀ := by unfold c₀; positivity
    calc (M : ℝ) * (q : ℝ) ^ (d + 1) * ((d + 1).factorial : ℝ)
        = c₀ * ((m.choose (d + 1) : ℝ) * ((d + 1).factorial : ℝ)) * (q : ℝ) ^ (d + 1) := by
          rw [hM_eq]; ring
      _ ≤ c₀ * (m : ℝ) ^ (d + 1) * (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (d + 1) := by
          have h1 := hfact_choose_le m (d + 1)
          have h2 : c₀ * ((m.choose (d + 1) : ℝ) * ((d + 1).factorial : ℝ)) ≤ c₀ * (m : ℝ) ^ (d + 1) :=
            mul_le_mul_of_nonneg_left h1 hc₀_nn
          exact mul_le_mul h2 hqpow (by positivity) (by positivity)
      _ = c₀ * ((n : ℝ) + (m : ℝ)) ^ (d + 1) := by
          rw [div_pow]; field_simp [hm_posR.ne']
  have hterm2 : (m : ℝ) * (q.choose 2 : ℝ) * (n.choose (d - 1) : ℝ) * ((d + 1).factorial : ℝ) ≤
      ((d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ))) * ((n : ℝ) + (m : ℝ)) ^ (d + 1) := by
    have hq2 : (q.choose 2 : ℝ) ≤ (q : ℝ) ^ 2 / 2 := by
      have := hfact_choose_le q 2
      have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
      rw [hfac2] at this
      linarith
    have hfac_split : ((d + 1).factorial : ℝ) =
        ((d : ℝ) + 1) * (d : ℝ) * ((d - 1).factorial : ℝ) := by
      have hd_eq : d = (d - 1) + 1 := by omega
      conv_lhs => rw [Nat.factorial_succ, hd_eq, Nat.factorial_succ]
      push_cast
      have : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hd_eq.symm
      rw [this]; ring
    have hnd1 : (n.choose (d - 1) : ℝ) * ((d - 1).factorial : ℝ) ≤ (n : ℝ) ^ (d - 1) :=
      hfact_choose_le n (d - 1)
    have hq2_pow : (q : ℝ) ^ 2 ≤ (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hqR 2
    have hn_pow : (n : ℝ) ^ (d - 1) ≤ ((n : ℝ) + (m : ℝ)) ^ (d - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) (d - 1)
    have hexp_eq : ((n : ℝ) + (m : ℝ)) ^ 2 * ((n : ℝ) + (m : ℝ)) ^ (d - 1) =
        ((n : ℝ) + (m : ℝ)) ^ (d + 1) := by
      rw [← pow_add]
      congr 1; omega
    calc (m : ℝ) * (q.choose 2 : ℝ) * (n.choose (d - 1) : ℝ) * ((d + 1).factorial : ℝ)
        = (m : ℝ) * (q.choose 2 : ℝ) * ((d : ℝ) + 1) * (d : ℝ) *
            ((n.choose (d - 1) : ℝ) * ((d - 1).factorial : ℝ)) := by
          rw [hfac_split]; ring
      _ ≤ (m : ℝ) * ((q : ℝ) ^ 2 / 2) * ((d : ℝ) + 1) * (d : ℝ) * (n : ℝ) ^ (d - 1) := by
          gcongr
      _ ≤ (m : ℝ) * ((((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ 2 / 2) * ((d : ℝ) + 1) * (d : ℝ) *
            ((n : ℝ) + (m : ℝ)) ^ (d - 1) := by
          gcongr
      _ = ((d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ))) *
            (((n : ℝ) + (m : ℝ)) ^ 2 * ((n : ℝ) + (m : ℝ)) ^ (d - 1)) := by
          rw [div_pow]; field_simp [hm_posR.ne']
      _ = ((d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ))) * ((n : ℝ) + (m : ℝ)) ^ (d + 1) := by
          rw [hexp_eq]
  have hmaxR : (maxStabbed En f : ℝ) ≤
      (M : ℝ) * (q : ℝ) ^ (d + 1) + (m : ℝ) * (q.choose 2 : ℝ) * (n.choose (d - 1) : ℝ) := by
    exact_mod_cast hmax_le
  have hnum_le : (maxStabbed En f : ℝ) * ((d + 1).factorial : ℝ) ≤
      (c₀ + (d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ))) * ((n : ℝ) + (m : ℝ)) ^ (d + 1) := by
    calc (maxStabbed En f : ℝ) * ((d + 1).factorial : ℝ)
        ≤ ((M : ℝ) * (q : ℝ) ^ (d + 1) +
            (m : ℝ) * (q.choose 2 : ℝ) * (n.choose (d - 1) : ℝ)) * ((d + 1).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hmaxR hfac_d1_pos.le
      _ = (M : ℝ) * (q : ℝ) ^ (d + 1) * ((d + 1).factorial : ℝ) +
            (m : ℝ) * (q.choose 2 : ℝ) * (n.choose (d - 1) : ℝ) * ((d + 1).factorial : ℝ) := by
          ring
      _ ≤ c₀ * ((n : ℝ) + (m : ℝ)) ^ (d + 1) +
            ((d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ))) * ((n : ℝ) + (m : ℝ)) ^ (d + 1) :=
          add_le_add hterm1 hterm2
      _ = (c₀ + (d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ))) * ((n : ℝ) + (m : ℝ)) ^ (d + 1) := by
          ring
  calc cComplete d n
      = overlapNumber d En := rfl
    _ ≤ (maxStabbed En f : ℝ) / (En.card : ℝ) := overlapNumber_le En f hf_inj
    _ = ((maxStabbed En f : ℝ) * ((d + 1).factorial : ℝ)) /
          ((n.choose (d + 1) : ℝ) * ((d + 1).factorial : ℝ)) := by
        rw [hEn_card, mul_div_mul_right _ _ hfac_d1_pos.ne']
    _ ≤ ((c₀ + (d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ))) * ((n : ℝ) + (m : ℝ)) ^ (d + 1)) /
          (((n : ℝ) - (d : ℝ)) ^ (d + 1)) := by
        have h1 : (maxStabbed En f : ℝ) * ((d + 1).factorial : ℝ) /
            ((n.choose (d + 1) : ℝ) * ((d + 1).factorial : ℝ)) ≤
          (maxStabbed En f : ℝ) * ((d + 1).factorial : ℝ) / (((n : ℝ) - (d : ℝ)) ^ (d + 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hchoose_lb
        exact h1.trans (div_le_div_of_nonneg_right hnum_le (by positivity))
    _ = (c₀ + (d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ))) *
          (((n : ℝ) + (m : ℝ)) / ((n : ℝ) - (d : ℝ))) ^ (d + 1) := by
        rw [div_pow, mul_div_assoc]

lemma tendsto_cComplete {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto (fun n => cComplete d n) Filter.atTop (nhds (cDim d)) := by
  set S_lb : Set ℝ := {r : ℝ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → r ≤ cComplete d n}
  have hS_ne : S_lb.Nonempty := ⟨0, ⟨0, fun n _ => overlapNumber_nonneg hd _⟩⟩
  have hS_bdd : BddAbove S_lb := by
    refine ⟨1, ?_⟩
    rintro r ⟨N, hN⟩
    exact (hN N (le_refl N)).trans (overlapNumber_le_one hd _)
  set L := sSup S_lb
  have hconv : Filter.Tendsto (fun n => cComplete d n) Filter.atTop (nhds L) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    -- Lower bound: eventually L - η < cComplete d n
    have hlt_L : L - η < sSup S_lb := by linarith
    obtain ⟨r, ⟨N₁, hN₁⟩, hr_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt_L
    -- Upper bound: pick large m with cComplete d m < L + η / 4
    have hnot_in : L + η / 4 ∉ S_lb := fun hin => by
      have := le_csSup hS_bdd hin
      linarith
    simp only [S_lb, Set.mem_ofPred_eq, not_exists, not_forall, not_le] at hnot_in
    set M₀ := max (d + 1) (Nat.ceil (4 * (d : ℝ) * ((d : ℝ) + 1) / η) + 1)
    obtain ⟨m, hm_ge, hm_lt⟩ := hnot_in M₀
    have hm_d1 : d + 1 ≤ m := (le_max_left _ _).trans hm_ge
    have hm_big : (d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ)) < η / 4 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_lt_iff₀ (by positivity)]
      have hceil : 4 * (d : ℝ) * ((d : ℝ) + 1) / η < (m : ℝ) := by
        have h1 : Nat.ceil (4 * (d : ℝ) * ((d : ℝ) + 1) / η) + 1 ≤ m := (le_max_right _ _).trans hm_ge
        have h2 : 4 * (d : ℝ) * ((d : ℝ) + 1) / η ≤ (Nat.ceil (4 * (d : ℝ) * ((d : ℝ) + 1) / η) : ℝ) :=
          Nat.le_ceil _
        have h3 : (Nat.ceil (4 * (d : ℝ) * ((d : ℝ) + 1) / η) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
        linarith
      have h4 := (div_lt_iff₀ hη).mp hceil
      have h5 : (η / 4) * (2 * (m : ℝ)) = (m : ℝ) * η / 2 := by ring
      have h6 : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 1) := by positivity
      linarith
    -- Pick injective g : Fin m → Fin d → ℝ witnessing cComplete d m < L + η / 4
    have hinf_ne : {r : ℝ | ∃ f : Fin m → (Fin d → ℝ), Function.Injective f ∧
        r = (maxStabbed (completeHypergraph d m) f : ℝ) / ((completeHypergraph d m).card : ℝ)}.Nonempty := by
      obtain ⟨f₀, hf₀⟩ := exists_inj_fin_vec (n := m) hd
      exact ⟨_, ⟨f₀, hf₀, rfl⟩⟩
    obtain ⟨r₀, ⟨g, hg_inj, rfl⟩, hr₀_lt⟩ := exists_lt_of_csInf_lt hinf_ne hm_lt
    have hEm_card : (completeHypergraph d m).card = m.choose (d + 1) := by
      simp [completeHypergraph, Finset.card_powersetCard]
    rw [hEm_card] at hr₀_lt
    set c₀ := (maxStabbed (completeHypergraph d m) g : ℝ) / (m.choose (d + 1) : ℝ)
    have hsum_lt : c₀ + (d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ)) < L + η / 2 := by
      linarith
    have hsum_nn : 0 ≤ c₀ + (d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ)) := by
      have : 0 ≤ c₀ := by unfold c₀; positivity
      positivity
    -- Show ((n + m) / (n - d))^(d + 1) → 1 as n → ∞
    have hratio_lim : Filter.Tendsto
        (fun n : ℕ => (((n : ℝ) + (m : ℝ)) / ((n : ℝ) - (d : ℝ))) ^ (d + 1))
        Filter.atTop (nhds 1) := by
      have hbase : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + (m : ℝ)) / ((n : ℝ) - (d : ℝ)))
          Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + (m : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - (d : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        have hdiv : Filter.Tendsto
            (fun n : ℕ => ((1 : ℝ) + (m : ℝ) / (n : ℝ)) / ((1 : ℝ) - (d : ℝ) / (n : ℝ)))
            Filter.atTop (nhds ((1 + 0) / (1 - 0))) := h1.div h2 (by norm_num)
        simp only [add_zero, sub_zero, div_one] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (d + 1)] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        field_simp [hn_pos.ne']
      simpa using hbase.pow (d + 1)
    have hprod_lim : Filter.Tendsto
        (fun n : ℕ => (c₀ + (d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ))) *
          (((n : ℝ) + (m : ℝ)) / ((n : ℝ) - (d : ℝ))) ^ (d + 1))
        Filter.atTop (nhds (c₀ + (d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ)))) := by
      simpa using hratio_lim.const_mul (c₀ + (d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ)))
    have hev_upper := (tendsto_order.mp hprod_lim).2 (L + η) (by linarith)
    rw [Filter.eventually_atTop] at hev_upper
    rcases hev_upper with ⟨N₂, hN₂⟩
    refine ⟨max (max N₁ N₂) (d + 1), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn)
    have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)
    have hnd : d + 1 ≤ n := (le_max_right _ _).trans hn
    have hlo : L - η < cComplete d n := lt_of_lt_of_le hr_gt (hN₁ n hn1)
    have hhi : cComplete d n < L + η :=
      lt_of_le_of_lt (blowup_cComplete_bound hd hm_d1 hnd g hg_inj) (hN₂ n hn2)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have heq : cDim d = L := hconv.limUnder_eq
  rw [heq]
  exact hconv

theorem prove_claim_8 : claim_8 := by
  intro d Δ hd hΔ ε hε
  have hlim := tendsto_cComplete hd
  have hev := (tendsto_order.mp hlim).2 (cDim d + ε / 3) (by linarith)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₁, hN₁⟩
  set N₂ := Nat.ceil ((512 : ℝ) * (ε / 2)⁻¹ ^ 3 * (d : ℝ) ^ 9 * (Δ : ℝ) ^ 3)
  refine ⟨max (max N₁ N₂) (d + 1), fun n hn H hH hnoiso hdeg => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hnd : d + 1 ≤ n := (le_max_right _ _).trans hn
  have hc_lt : cComplete d n < cDim d + ε / 2 := lt_trans (hN₁ n hn1) (by linarith)
  have hinf_ne : {r : ℝ | ∃ f : Fin n → (Fin d → ℝ), Function.Injective f ∧
      r = (maxStabbed (completeHypergraph d n) f : ℝ) / ((completeHypergraph d n).card : ℝ)}.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := exists_inj_fin_vec (n := n) hd
    exact ⟨_, ⟨f₀, hf₀, rfl⟩⟩
  obtain ⟨r₀, ⟨g, hg_inj, rfl⟩, hr₀_lt⟩ := exists_lt_of_csInf_lt hinf_ne hc_lt
  set P : Finset (Fin d → ℝ) := Finset.univ.image g
  have hP_card : P.card = n := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hEn_card : (completeHypergraph d n).card = n.choose (d + 1) := by
    simp [completeHypergraph, Finset.card_powersetCard]
  rw [hEn_card] at hr₀_lt
  have hP_stab : ∀ q : Fin d → ℝ,
      (((P.powersetCard (d + 1)).filter
        (fun S : Finset (Fin d → ℝ) => q ∈ convexHull ℝ (S : Set (Fin d → ℝ)))).card : ℝ) ≤
        (cDim d + ε / 2) * (n.choose (d + 1) : ℝ) := by
    intro q
    have hbij : ((P.powersetCard (d + 1)).filter
        (fun S : Finset (Fin d → ℝ) => q ∈ convexHull ℝ (S : Set (Fin d → ℝ)))).card =
        ((completeHypergraph d n).filter
          (fun e : Finset (Fin n) => q ∈ convexHull ℝ (g '' (e : Set (Fin n))))).card := by
      refine (Finset.card_bij (fun e _ => e.image g) ?_ ?_ ?_).symm
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        have he_card : e.card = d + 1 := (Finset.mem_powersetCard.mp he.1).2
        refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact Finset.mem_image_of_mem g (Finset.mem_univ i)
        · rw [Finset.card_image_of_injective _ hg_inj, he_card]
        · simpa [Finset.coe_image] using he.2
      · intro e₁ _ e₂ _ hEq
        ext i
        have := Finset.ext_iff.mp hEq (g i)
        simpa [Finset.mem_image, hg_inj.eq_iff] using this
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        let e : Finset (Fin n) := Finset.univ.filter (fun i => g i ∈ S)
        have he_img : e.image g = S := by
          ext x
          simp only [e, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hx
            rcases Finset.mem_image.mp (hS.1.1 hx) with ⟨i, _, rfl⟩
            exact ⟨i, hx, rfl⟩
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩, he_img⟩
        · have := Finset.card_image_of_injective e hg_inj
          rw [he_img, hS.1.2] at this
          exact this.symm
        · simpa [← Finset.coe_image, he_img] using hS.2
    rw [hbij]
    have hch_pos : (0 : ℝ) < (n.choose (d + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnd)
    have hle1 : (((completeHypergraph d n).filter
        (fun e : Finset (Fin n) => q ∈ convexHull ℝ (g '' (e : Set (Fin n))))).card : ℝ) ≤
        (maxStabbed (completeHypergraph d n) g : ℝ) := by
      exact_mod_cast le_maxStabbed (completeHypergraph d n) g q
    have hle2 : (maxStabbed (completeHypergraph d n) g : ℝ) ≤
        (cDim d + ε / 2) * (n.choose (d + 1) : ℝ) :=
      (div_le_iff₀ hch_pos).mp hr₀_lt.le
    exact hle1.trans hle2
  have hn_bnd : (512 : ℝ) * (ε / 2)⁻¹ ^ 3 * (d : ℝ) ^ 9 * (Δ : ℝ) ^ 3 ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil ((512 : ℝ) * (ε / 2)⁻¹ ^ 3 * (d : ℝ) ^ 9 * (Δ : ℝ) ^ 3)
    have h2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  obtain ⟨f, hf⟩ := prove_claim_26 d Δ hd hΔ (ε / 2) (by linarith) n hn_bnd
    H hH hnoiso hdeg P hP_card (cDim d + ε / 2) hP_stab
  let f' : Fin n → (Fin d → ℝ) := fun v => (f v : Fin d → ℝ)
  have hf'_inj : Function.Injective f' := Subtype.val_injective.comp f.injective
  have hH_pos : 0 < H.card := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (hnoiso ⟨0, by omega⟩)
    exact Finset.card_pos.mpr ⟨e, (Finset.mem_filter.mp he).1⟩
  have hmax_le : (maxStabbed H f' : ℝ) ≤ (cDim d + ε) * (H.card : ℝ) := by
    have hnat : ∀ q : Fin d → ℝ,
        ((H.filter (fun e : Finset (Fin n) => q ∈ convexHull ℝ (f' '' (e : Set (Fin n))))).card : ℝ) ≤
          (cDim d + ε) * (H.card : ℝ) := by
      intro q
      have hq := hf q
      have : cDim d + ε / 2 + ε / 2 = cDim d + ε := by ring
      simpa [f', this] using hq
    -- Obtain a witness q achieving maxStabbed H f' (Wait: sSup of nonempty finite Nat set is attained!)
    have hfin : {m : ℕ | ∃ p : Fin d → ℝ,
        (H.filter (fun e : Finset (Fin n) => p ∈ convexHull ℝ (f' '' (e : Set (Fin n))))).card = m}.Finite :=
      (Set.finite_Iic H.card).subset (by rintro k ⟨q, rfl⟩; exact Finset.card_filter_le _ _)
    have hne : {m : ℕ | ∃ p : Fin d → ℝ,
        (H.filter (fun e : Finset (Fin n) => p ∈ convexHull ℝ (f' '' (e : Set (Fin n))))).card = m}.Nonempty :=
      ⟨_, ⟨0, rfl⟩⟩
    have hmem : maxStabbed H f' ∈ {m : ℕ | ∃ p : Fin d → ℝ,
        (H.filter (fun e : Finset (Fin n) => p ∈ convexHull ℝ (f' '' (e : Set (Fin n))))).card = m} :=
      Nat.sSup_mem hne hfin.bddAbove
    rcases hmem with ⟨q, hq⟩
    rw [← hq]
    exact hnat q
  calc overlapNumber d H
      ≤ (maxStabbed H f' : ℝ) / (H.card : ℝ) := overlapNumber_le H f' hf'_inj
    _ ≤ cDim d + ε := (div_le_iff₀ (Nat.cast_pos.mpr hH_pos)).mpr hmax_le

/-- Proposition 7.1 (2D radial partition with explicit bound k >= 12/eps + 1). -/
def claim_22 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (k : ℕ), 12 / ε + 1 ≤ (k : ℝ) →
    ∀ (μ : Measure (Fin 2 → ℝ)), IsFiniteMeasure μ → HyperplaneNull μ →
      ∀ (q : Fin 2 → ℝ),
        ∃ A : Fin k → Set (Fin 2 → ℝ),
          (∀ i, MeasurableSet (A i)) ∧
          Pairwise (Function.onFun Disjoint A) ∧
          (⋃ i, A i) = Set.univ ∧
          (∀ i, (μ (A i)).toReal = (μ Set.univ).toReal / (k : ℝ)) ∧
          ((((Finset.univ : Finset (Fin k)).powersetCard 3).filter
            (fun I => ¬ IsHomogeneousSub q A I)).card : ℝ) ≤
            ε * (k.choose 3 : ℝ)

/-! Helpers for polarAngle and 2D convex hull -/

lemma polarAngle_mem_Ico (v : Fin 2 → ℝ) :
    0 ≤ polarAngle v ∧ polarAngle v < 2 * Real.pi := by
  unfold polarAngle
  dsimp only
  have hlo := Complex.neg_pi_lt_arg (⟨v 0, v 1⟩ : ℂ)
  have hhi := Complex.arg_le_pi (⟨v 0, v 1⟩ : ℂ)
  split_ifs with h
  · exact ⟨h, by linarith [Real.pi_pos]⟩
  · push Not at h
    exact ⟨by linarith, by linarith⟩

lemma polarAngle_cos_sin (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    let r := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
    0 < r ∧ v 0 = r * Real.cos (polarAngle v) ∧ v 1 = r * Real.sin (polarAngle v) := by
  intro r
  set z : ℂ := ⟨v 0, v 1⟩
  have hz : z ≠ 0 := by
    intro h0
    apply hv
    ext i; fin_cases i
    · simpa [z] using congrArg Complex.re h0
    · simpa [z] using congrArg Complex.im h0
  have hnorm_sq : v 0 ^ 2 + v 1 ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z, sq]
  have hr_eq : r = ‖z‖ := by
    simp only [r, hnorm_sq]
    exact Real.sqrt_sq (norm_nonneg z)
  have hr_pos : 0 < r := hr_eq ▸ norm_pos_iff.mpr hz
  have hcos_eq : Real.cos (polarAngle v) = Real.cos (Complex.arg z) := by
    unfold polarAngle
    dsimp only
    split_ifs
    · rfl
    · exact Real.cos_add_two_pi _
  have hsin_eq : Real.sin (polarAngle v) = Real.sin (Complex.arg z) := by
    unfold polarAngle
    dsimp only
    split_ifs
    · rfl
    · exact Real.sin_add_two_pi _
  refine ⟨hr_pos, ?_, ?_⟩
  · rw [hr_eq, hcos_eq, Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  · rw [hr_eq, hsin_eq, Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

lemma measurable_polarAngle : Measurable polarAngle := by
  have htoC : Measurable (fun v : Fin 2 → ℝ => (⟨v 0, v 1⟩ : ℂ)) := by
    have hcont : Continuous (fun v : Fin 2 → ℝ => (⟨v 0, v 1⟩ : ℂ)) := by
      have : (fun v : Fin 2 → ℝ => (⟨v 0, v 1⟩ : ℂ)) =
          fun v => (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
        funext v; apply Complex.ext <;> simp
      rw [this]
      fun_prop
    exact hcont.measurable
  have harg : Measurable (fun v : Fin 2 → ℝ => Complex.arg ⟨v 0, v 1⟩) :=
    Complex.measurable_arg.comp htoC
  have hset : MeasurableSet {v : Fin 2 → ℝ | 0 ≤ Complex.arg ⟨v 0, v 1⟩} :=
    measurableSet_le measurable_const harg
  exact Measurable.ite hset harg (harg.add measurable_const)

lemma measure_ray_zero {μ : Measure (Fin 2 → ℝ)} (hnull : HyperplaneNull μ)
    (q : Fin 2 → ℝ) (α : ℝ) :
    μ {x : Fin 2 → ℝ | x ≠ q ∧ polarAngle (x - q) = α} = 0 := by
  let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => Real.sin α * v 0 - Real.cos α * v 1
      map_add' := fun u v => by simp; ring
      map_smul' := fun c v => by simp; ring }
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : Real.sin α = 0 := by
      have := congrArg (fun φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ => φ ![1, 0]) h0
      simpa [f] using this
    have h2 : Real.cos α = 0 := by
      have := congrArg (fun φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ => φ ![0, 1]) h0
      simpa [f] using this
    have hsq := Real.sin_sq_add_cos_sq α
    rw [h1, h2] at hsq
    norm_num at hsq
  have hsub : {x : Fin 2 → ℝ | x ≠ q ∧ polarAngle (x - q) = α} ⊆ {x | f x = f q} := by
    rintro x ⟨hne, hα⟩
    have hv : x - q ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨_, hc, hs⟩ := polarAngle_cos_sin (x - q) hv
    rw [hα] at hc hs
    change Real.sin α * x 0 - Real.cos α * x 1 = Real.sin α * q 0 - Real.cos α * q 1
    have h0 : (x - q) 0 = x 0 - q 0 := rfl
    have h1 : (x - q) 1 = x 1 - q 1 := rfl
    rw [h0] at hc; rw [h1] at hs
    linear_combination Real.sin α * hc - Real.cos α * hs
  exact measure_mono_null hsub (hnull f (f q) hf_ne)

lemma measure_singleton_zero {μ : Measure (Fin 2 → ℝ)} (hnull : HyperplaneNull μ)
    (q : Fin 2 → ℝ) : μ ({q} : Set (Fin 2 → ℝ)) = 0 := by
  let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (0 : Fin 2)
  have hf_ne : f ≠ 0 := by
    intro h0
    have := congrArg (fun φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ => φ ![1, 0]) h0
    simp [f] at this
  exact measure_mono_null (fun x hx => by simp only [Set.mem_singleton_iff] at hx; simp [hx])
    (hnull f (f q) hf_ne)

/-- Exact angle characterization of when q lies in conv {v0, v1, v2} for sorted polar angles. -/
lemma mem_convexHull_three_iff_angles {q v0 v1 v2 : Fin 2 → ℝ}
    (h0 : v0 ≠ q) (h1 : v1 ≠ q) (h2 : v2 ≠ q)
    (h01 : polarAngle (v0 - q) < polarAngle (v1 - q))
    (h12 : polarAngle (v1 - q) < polarAngle (v2 - q)) :
    q ∈ convexHull ℝ ({v0, v1, v2} : Set (Fin 2 → ℝ)) ↔
      polarAngle (v1 - q) - polarAngle (v0 - q) ≤ Real.pi ∧
      polarAngle (v2 - q) - polarAngle (v1 - q) ≤ Real.pi ∧
      Real.pi ≤ polarAngle (v2 - q) - polarAngle (v0 - q) := by
  set α := polarAngle (v0 - q)
  set β := polarAngle (v1 - q)
  set γ := polarAngle (v2 - q)
  have hαβ : α < β := h01
  have hβγ : β < γ := h12
  have hα0 : 0 ≤ α := (polarAngle_mem_Ico (v0 - q)).1
  have hγ2 : γ < 2 * Real.pi := (polarAngle_mem_Ico (v2 - q)).2
  set r0 := Real.sqrt ((v0 - q) 0 ^ 2 + (v0 - q) 1 ^ 2)
  set r1 := Real.sqrt ((v1 - q) 0 ^ 2 + (v1 - q) 1 ^ 2)
  set r2 := Real.sqrt ((v2 - q) 0 ^ 2 + (v2 - q) 1 ^ 2)
  obtain ⟨hr0_pos, hv0x, hv0y⟩ := polarAngle_cos_sin (v0 - q) (sub_ne_zero.mpr h0)
  obtain ⟨hr1_pos, hv1x, hv1y⟩ := polarAngle_cos_sin (v1 - q) (sub_ne_zero.mpr h1)
  obtain ⟨hr2_pos, hv2x, hv2y⟩ := polarAngle_cos_sin (v2 - q) (sub_ne_zero.mpr h2)
  constructor
  · intro hq
    -- Show each gap ≤ π by exhibiting a strictly separating linear functional if any gap > π
    have hsep : ∀ φ : ℝ,
        0 < Real.cos (α - φ) → 0 < Real.cos (β - φ) → 0 < Real.cos (γ - φ) → False := by
      intro φ hc0 hc1 hc2
      let ℓ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x => Real.cos φ * x 0 + Real.sin φ * x 1
          map_add' := fun u v => by simp; ring
          map_smul' := fun c v => by simp; ring }
      have hpos_pt : ∀ v ∈ ({v0, v1, v2} : Set (Fin 2 → ℝ)), ℓ q < ℓ v := by
        intro v hv
        have hdot : ∀ (u : Fin 2 → ℝ) (r θ : ℝ),
            0 < r → (u - q) 0 = r * Real.cos θ → (u - q) 1 = r * Real.sin θ →
            0 < Real.cos (θ - φ) → ℓ q < ℓ u := by
          intro u r θ hr hux huy hc
          have hsub : ℓ u - ℓ q = r * Real.cos (θ - φ) := by
            have h0' : (u - q) 0 = u 0 - q 0 := rfl
            have h1' : (u - q) 1 = u 1 - q 1 := rfl
            rw [h0'] at hux; rw [h1'] at huy
            rw [Real.cos_sub]
            simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk]
            linear_combination Real.cos φ * hux + Real.sin φ * huy
          linarith [mul_pos hr hc]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with hv | hv | hv <;> rw [hv]
        · exact hdot v0 r0 α hr0_pos hv0x hv0y hc0
        · exact hdot v1 r1 β hr1_pos hv1x hv1y hc1
        · exact hdot v2 r2 γ hr2_pos hv2x hv2y hc2
      have hconv_half : Convex ℝ {x : Fin 2 → ℝ | ℓ q < ℓ x} := by
        intro x hx y hy a b ha hb hab
        change ℓ q < ℓ x at hx
        change ℓ q < ℓ y at hy
        change ℓ q < ℓ (a • x + b • y)
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy
        · have h1 : a * ℓ q < a * ℓ x := mul_lt_mul_of_pos_left hx ha'
          have h2 : b * ℓ q ≤ b * ℓ y := mul_le_mul_of_nonneg_left hy.le hb
          have h3 : a * ℓ q + b * ℓ q = ℓ q := by
            calc a * ℓ q + b * ℓ q = (a + b) * ℓ q := by ring
              _ = ℓ q := by rw [hab, one_mul]
          linarith
      have hq_in : q ∈ {x : Fin 2 → ℝ | ℓ q < ℓ x} :=
        convexHull_min (fun v hv => hpos_pt v hv) hconv_half hq
      exact lt_irrefl (ℓ q) hq_in
    refine ⟨?_, ?_, ?_⟩
    · by_contra hgt; push Not at hgt
      -- β - α > π; take φ = (α + β)/2 + π
      set φ := (α + β) / 2 + Real.pi
      have hc0 : 0 < Real.cos (α - φ) := by
        have : α - φ = -((β - α) / 2) - Real.pi := by ring
        rw [this, Real.cos_sub_pi, Real.cos_neg]
        have h1 : Real.pi / 2 < (β - α) / 2 := by linarith
        have h2 : (β - α) / 2 < Real.pi := by linarith
        have hneg : Real.cos ((β - α) / 2) < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)
        linarith
      have hc1 : 0 < Real.cos (β - φ) := by
        have : β - φ = (β - α) / 2 - Real.pi := by ring
        rw [this, Real.cos_sub_pi]
        have h1 : Real.pi / 2 < (β - α) / 2 := by linarith
        have h2 : (β - α) / 2 < Real.pi := by linarith
        have hneg : Real.cos ((β - α) / 2) < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)
        linarith
      have hc2 : 0 < Real.cos (γ - φ) := by
        have h1 : -(Real.pi / 2) < γ - φ := by simp only [φ]; linarith
        have h2 : γ - φ < Real.pi / 2 := by simp only [φ]; linarith
        exact Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
      exact hsep φ hc0 hc1 hc2
    · by_contra hgt; push Not at hgt
      -- γ - β > π; take φ = (β + γ)/2 - π
      set φ := (β + γ) / 2 - Real.pi
      have hc0 : 0 < Real.cos (α - φ) := by
        have h1 : -(Real.pi / 2) < α - φ := by simp only [φ]; linarith
        have h2 : α - φ < Real.pi / 2 := by simp only [φ]; linarith
        exact Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
      have hc1 : 0 < Real.cos (β - φ) := by
        have : β - φ = Real.pi - (γ - β) / 2 := by ring
        rw [this, Real.cos_pi_sub]
        have hneg : Real.cos ((γ - β) / 2) < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
        linarith
      have hc2 : 0 < Real.cos (γ - φ) := by
        have : γ - φ = (γ - β) / 2 + Real.pi := by ring
        rw [this, Real.cos_add_pi]
        have hneg : Real.cos ((γ - β) / 2) < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
        linarith
      exact hsep φ hc0 hc1 hc2
    · by_contra hlt; push Not at hlt
      -- γ - α < π; take φ = (α + γ)/2
      set φ := (α + γ) / 2
      have hc0 : 0 < Real.cos (α - φ) :=
        Real.cos_pos_of_mem_Ioo ⟨by simp only [φ]; linarith, by simp only [φ]; linarith⟩
      have hc1 : 0 < Real.cos (β - φ) :=
        Real.cos_pos_of_mem_Ioo ⟨by simp only [φ]; linarith, by simp only [φ]; linarith⟩
      have hc2 : 0 < Real.cos (γ - φ) :=
        Real.cos_pos_of_mem_Ioo ⟨by simp only [φ]; linarith, by simp only [φ]; linarith⟩
      exact hsep φ hc0 hc1 hc2
  · rintro ⟨hba, hcb, hca⟩
    -- Explicit convex combination using trig identity:
    -- sin(γ - β) u0 + sin(2π + α - γ) u1 + sin(β - α) u2 = 0
    set s0 := Real.sin (γ - β)
    set s1 := Real.sin (2 * Real.pi + α - γ)
    set s2 := Real.sin (β - α)
    have hs0_nn : 0 ≤ s0 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hcb
    have hs1_nn : 0 ≤ s1 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hs2_nn : 0 ≤ s2 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hba
    have hsum_s_pos : 0 < s0 + s1 + s2 := by
      -- Cannot have all three gaps = π since their sum is 2π and all are > 0
      by_cases h1 : β - α < Real.pi
      · have : 0 < s2 := Real.sin_pos_of_pos_of_lt_pi (by linarith) h1
        linarith
      · have hba_eq : β - α = Real.pi := by linarith
        have hcb_lt : γ - β < Real.pi := by linarith
        have : 0 < s0 := Real.sin_pos_of_pos_of_lt_pi (by linarith) hcb_lt
        linarith
    set a0 := s0 / r0
    set a1 := s1 / r1
    set a2 := s2 / r2
    have ha0_nn : 0 ≤ a0 := div_nonneg hs0_nn hr0_pos.le
    have ha1_nn : 0 ≤ a1 := div_nonneg hs1_nn hr1_pos.le
    have ha2_nn : 0 ≤ a2 := div_nonneg hs2_nn hr2_pos.le
    have hA_pos : 0 < a0 + a1 + a2 := by
      rcases lt_or_eq_of_le hs0_nn with h | h
      · linarith [div_pos h hr0_pos]
      · rcases lt_or_eq_of_le hs1_nn with h' | h'
        · linarith [div_pos h' hr1_pos]
        · have hs2_pos : 0 < s2 := by linarith
          linarith [div_pos hs2_pos hr2_pos]
    set S := a0 + a1 + a2
    have htrig_x : s0 * Real.cos α + s1 * Real.cos β + s2 * Real.cos γ = 0 := by
      have hs1_eq : s1 = Real.sin (α - γ) := by
        simp only [s1]
        have : 2 * Real.pi + α - γ = (α - γ) + 2 * Real.pi := by ring
        rw [this, Real.sin_add_two_pi]
      rw [hs1_eq]
      simp only [s0, s2, Real.sin_sub]
      ring
    have htrig_y : s0 * Real.sin α + s1 * Real.sin β + s2 * Real.sin γ = 0 := by
      have hs1_eq : s1 = Real.sin (α - γ) := by
        simp only [s1]
        have : 2 * Real.pi + α - γ = (α - γ) + 2 * Real.pi := by ring
        rw [this, Real.sin_add_two_pi]
      rw [hs1_eq]
      simp only [s0, s2, Real.sin_sub]
      ring
    have hcomb_eq : (a0 / S) • v0 + (a1 / S) • v1 + (a2 / S) • v2 = q := by
      ext i; fin_cases i
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
        have h0x : v0 0 = q 0 + r0 * Real.cos α := by
          have : (v0 - q) 0 = v0 0 - q 0 := rfl; linarith
        have h1x : v1 0 = q 0 + r1 * Real.cos β := by
          have : (v1 - q) 0 = v1 0 - q 0 := rfl; linarith
        have h2x : v2 0 = q 0 + r2 * Real.cos γ := by
          have : (v2 - q) 0 = v2 0 - q 0 := rfl; linarith
        rw [h0x, h1x, h2x]
        have hmul0 : a0 * (r0 * Real.cos α) = s0 * Real.cos α := by
          simp only [a0]; rw [← mul_assoc, div_mul_cancel₀ _ hr0_pos.ne']
        have hmul1 : a1 * (r1 * Real.cos β) = s1 * Real.cos β := by
          simp only [a1]; rw [← mul_assoc, div_mul_cancel₀ _ hr1_pos.ne']
        have hmul2 : a2 * (r2 * Real.cos γ) = s2 * Real.cos γ := by
          simp only [a2]; rw [← mul_assoc, div_mul_cancel₀ _ hr2_pos.ne']
        have htot : a0 * (q 0 + r0 * Real.cos α) + a1 * (q 0 + r1 * Real.cos β) +
            a2 * (q 0 + r2 * Real.cos γ) = S * q 0 := by
          have : a0 * (q 0 + r0 * Real.cos α) + a1 * (q 0 + r1 * Real.cos β) +
              a2 * (q 0 + r2 * Real.cos γ) =
              (a0 + a1 + a2) * q 0 +
                (a0 * (r0 * Real.cos α) + a1 * (r1 * Real.cos β) + a2 * (r2 * Real.cos γ)) := by ring
          rw [this, hmul0, hmul1, hmul2, htrig_x, add_zero]
        have hS_ne : S ≠ 0 := hA_pos.ne'
        calc a0 / S * (q 0 + r0 * Real.cos α) + a1 / S * (q 0 + r1 * Real.cos β) +
              a2 / S * (q 0 + r2 * Real.cos γ)
            = (a0 * (q 0 + r0 * Real.cos α) + a1 * (q 0 + r1 * Real.cos β) +
                a2 * (q 0 + r2 * Real.cos γ)) / S := by ring
          _ = S * q 0 / S := by rw [htot]
          _ = q 0 := mul_div_cancel_left₀ _ hS_ne
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
        have h0y : v0 1 = q 1 + r0 * Real.sin α := by
          have : (v0 - q) 1 = v0 1 - q 1 := rfl; linarith
        have h1y : v1 1 = q 1 + r1 * Real.sin β := by
          have : (v1 - q) 1 = v1 1 - q 1 := rfl; linarith
        have h2y : v2 1 = q 1 + r2 * Real.sin γ := by
          have : (v2 - q) 1 = v2 1 - q 1 := rfl; linarith
        rw [h0y, h1y, h2y]
        have hmul0 : a0 * (r0 * Real.sin α) = s0 * Real.sin α := by
          simp only [a0]; rw [← mul_assoc, div_mul_cancel₀ _ hr0_pos.ne']
        have hmul1 : a1 * (r1 * Real.sin β) = s1 * Real.sin β := by
          simp only [a1]; rw [← mul_assoc, div_mul_cancel₀ _ hr1_pos.ne']
        have hmul2 : a2 * (r2 * Real.sin γ) = s2 * Real.sin γ := by
          simp only [a2]; rw [← mul_assoc, div_mul_cancel₀ _ hr2_pos.ne']
        have htot : a0 * (q 1 + r0 * Real.sin α) + a1 * (q 1 + r1 * Real.sin β) +
            a2 * (q 1 + r2 * Real.sin γ) = S * q 1 := by
          have : a0 * (q 1 + r0 * Real.sin α) + a1 * (q 1 + r1 * Real.sin β) +
              a2 * (q 1 + r2 * Real.sin γ) =
              (a0 + a1 + a2) * q 1 +
                (a0 * (r0 * Real.sin α) + a1 * (r1 * Real.sin β) + a2 * (r2 * Real.sin γ)) := by ring
          rw [this, hmul0, hmul1, hmul2, htrig_y, add_zero]
        have hS_ne : S ≠ 0 := hA_pos.ne'
        calc a0 / S * (q 1 + r0 * Real.sin α) + a1 / S * (q 1 + r1 * Real.sin β) +
              a2 / S * (q 1 + r2 * Real.sin γ)
            = (a0 * (q 1 + r0 * Real.sin α) + a1 * (q 1 + r1 * Real.sin β) +
                a2 * (q 1 + r2 * Real.sin γ)) / S := by ring
          _ = S * q 1 / S := by rw [htot]
          _ = q 1 := mul_div_cancel_left₀ _ hS_ne
    rw [convexHull_eq]
    have hS_ne : S ≠ 0 := hA_pos.ne'
    let w3 : Fin 3 → ℝ := ![a0 / S, a1 / S, a2 / S]
    let v3 : Fin 3 → (Fin 2 → ℝ) := ![v0, v1, v2]
    have hsum1 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w3 i = 1 := by
      simp only [Fin.sum_univ_three, w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      calc a0 / S + a1 / S + a2 / S = (a0 + a1 + a2) / S := by ring
        _ = S / S := rfl
        _ = 1 := div_self hS_ne
    refine ⟨Fin 3, Finset.univ, w3, v3, ?_, hsum1, ?_, ?_⟩
    · intro i _; fin_cases i
      · exact div_nonneg ha0_nn hA_pos.le
      · exact div_nonneg ha1_nn hA_pos.le
      · exact div_nonneg ha2_nn hA_pos.le
    · intro i _; fin_cases i <;> simp [v3]
    · rw [Finset.centerMass_eq_of_sum_1 Finset.univ v3 hsum1, Fin.sum_univ_three]
      simp only [w3, v3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      exact hcomb_eq

/-! Proof of Proposition 7.1 (claim_22) -/

set_option maxHeartbeats 600000 in
theorem prove_claim_22 : claim_22 := by
  intro ε hε k hk μ hfin hnull q
  have hk2 : 2 ≤ k := by
    have hpos : (0 : ℝ) < 12 / ε := div_pos (by norm_num) hε
    have hltR : ((1 : ℕ) : ℝ) < (k : ℝ) := by push_cast; linarith
    have hk_gt : 1 < k := Nat.cast_lt.mp hltR
    omega
  -- Define cumulative angular measure F : ℝ → ℝ on [0, 2π]
  let angSet (t : ℝ) : Set (Fin 2 → ℝ) := {x | x ≠ q ∧ polarAngle (x - q) < t}
  have hang_meas : ∀ t : ℝ, MeasurableSet (angSet t) := fun t =>
    (isClosed_singleton.measurableSet.compl).inter
      (measurableSet_lt (measurable_polarAngle.comp (measurable_id.sub measurable_const))
        measurable_const)
  let F : ℝ → ℝ := fun t => (μ (angSet t)).toReal
  have hF_mono : Monotone F := fun s t hst =>
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 hst⟩)
  have hF0 : F 0 = 0 := by
    have : angSet 0 = ∅ := by
      ext x; simp only [angSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _; exact (polarAngle_mem_Ico (x - q)).1
    simp [F, this]
  have hF2pi : F (2 * Real.pi) = (μ Set.univ).toReal := by
    have hEq : angSet (2 * Real.pi) = ({q}ᶜ : Set (Fin 2 → ℝ)) := by
      ext x; simp only [angSet, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, (polarAngle_mem_Ico (x - q)).2⟩⟩
    have hmeas : μ (angSet (2 * Real.pi)) = μ Set.univ := by
      rw [hEq]
      have hadd := measure_add_measure_compl (μ := μ) (s := ({q} : Set (Fin 2 → ℝ)))
        isClosed_singleton.measurableSet
      rw [measure_singleton_zero hnull q, zero_add] at hadd
      exact hadd
    simp [F, hmeas]
  -- Continuity of F on ℝ (via sequential monotone convergence + measure_ray_zero)
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [Metric.continuousAt_iff]
    intro δ hδ
    -- Left continuity via angSet (t - 1/(n+1)) ↑ angSet t
    have hleft : Filter.Tendsto (fun n : ℕ => μ (angSet (t - 1 / ((n : ℝ) + 1))))
        Filter.atTop (nhds (μ (angSet t))) := by
      have hmono_seq : Monotone (fun n : ℕ => angSet (t - 1 / ((n : ℝ) + 1))) := by
        intro a b hab x hx
        refine ⟨hx.1, lt_of_lt_of_le hx.2 ?_⟩
        have h1 : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
        linarith
      have hunion : (⋃ n : ℕ, angSet (t - 1 / ((n : ℝ) + 1))) = angSet t := by
        ext x
        simp only [Set.mem_iUnion, angSet, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨n, hne, hlt⟩
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact ⟨hne, by linarith⟩
        · rintro ⟨hne, hlt⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          exact ⟨n, hne, by linarith⟩
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop hmono_seq
    -- Right continuity via angSet (t + 1/(n+1)) ↓ {x ≠ q ∧ polarAngle ≤ t}
    have hright : Filter.Tendsto (fun n : ℕ => μ (angSet (t + 1 / ((n : ℝ) + 1))))
        Filter.atTop (nhds (μ (angSet t))) := by
      have hanti : Antitone (fun n : ℕ => angSet (t + 1 / ((n : ℝ) + 1))) := by
        intro a b hab x hx
        refine ⟨hx.1, lt_of_lt_of_le hx.2 ?_⟩
        have h1 : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
        linarith
      have hinter : (⋂ n : ℕ, angSet (t + 1 / ((n : ℝ) + 1))) =
          angSet t ∪ {x : Fin 2 → ℝ | x ≠ q ∧ polarAngle (x - q) = t} := by
        ext x
        simp only [Set.mem_iInter, Set.mem_union, angSet, Set.mem_ofPred_eq]
        constructor
        · intro hall
          have hne : x ≠ q := (hall 0).1
          have hle : polarAngle (x - q) ≤ t := by
            by_contra hgt; push Not at hgt
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
            linarith [(hall n).2]
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨hne, hlt⟩
          · exact Or.inr ⟨hne, heq⟩
        · rintro (⟨hne, hlt⟩ | ⟨hne, heq⟩) n
          · exact ⟨hne, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
          · exact ⟨hne, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
      have hmeas_eq : μ (angSet t ∪ {x : Fin 2 → ℝ | x ≠ q ∧ polarAngle (x - q) = t}) =
          μ (angSet t) := by
        refine le_antisymm ?_ (measure_mono Set.subset_union_left)
        calc μ (angSet t ∪ {x : Fin 2 → ℝ | x ≠ q ∧ polarAngle (x - q) = t})
            ≤ μ (angSet t) + μ {x : Fin 2 → ℝ | x ≠ q ∧ polarAngle (x - q) = t} := measure_union_le _ _
          _ = μ (angSet t) := by rw [measure_ray_zero hnull q t, add_zero]
      rw [← hmeas_eq, ← hinter]
      exact tendsto_measure_iInter_atTop (fun n => (hang_meas _).nullMeasurableSet) hanti
        ⟨0, measure_ne_top μ _⟩
    have hleftR : Filter.Tendsto (fun n : ℕ => F (t - 1 / ((n : ℝ) + 1))) Filter.atTop (nhds (F t)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hleft
    have hrightR : Filter.Tendsto (fun n : ℕ => F (t + 1 / ((n : ℝ) + 1))) Filter.atTop (nhds (F t)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hright
    rw [Metric.tendsto_atTop] at hleftR hrightR
    obtain ⟨N₁, hN₁⟩ := hleftR δ hδ
    obtain ⟨N₂, hN₂⟩ := hrightR δ hδ
    set N := max N₁ N₂
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢
    have hlo_s : t - 1 / ((N : ℝ) + 1) ≤ s := by linarith [(abs_lt.mp hs).1]
    have hhi_s : s ≤ t + 1 / ((N : ℝ) + 1) := by linarith [(abs_lt.mp hs).2]
    have h1 : F (t - 1 / ((N : ℝ) + 1)) ≤ F s := hF_mono hlo_s
    have h2 : F s ≤ F (t + 1 / ((N : ℝ) + 1)) := hF_mono hhi_s
    have h3 : |F (t - 1 / ((N : ℝ) + 1)) - F t| < δ := by
      simpa [Real.dist_eq] using hN₁ N (le_max_left _ _)
    have h4 : |F (t + 1 / ((N : ℝ) + 1)) - F t| < δ := by
      simpa [Real.dist_eq] using hN₂ N (le_max_right _ _)
    rw [abs_lt] at h3 h4 ⊢
    exact ⟨by linarith, by linarith⟩
  -- Build monotone cut angles θ : Fin (k + 1) → ℝ with θ 0 = 0, θ k = 2π, F (θ i) = i / k * M
  set M := (μ Set.univ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hex_seq : ∀ j : ℕ, j ≤ k →
      ∃ θ : Fin (j + 1) → ℝ,
        θ 0 = 0 ∧
        Monotone θ ∧
        (∀ i : Fin (j + 1), θ i ∈ Set.Icc 0 (2 * Real.pi)) ∧
        (∀ i : Fin (j + 1), F (θ i) = (i.1 : ℝ) / (k : ℝ) * M) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun _ => 0, rfl, fun a b _ => le_refl 0,
        fun _ => ⟨le_refl 0, by linarith [Real.pi_pos]⟩, fun i => ?_⟩
      simp [hF0]
    | succ j ih =>
      obtain ⟨θ', hθ'0, hθ'mono, hθ'rng, hθ'val⟩ := ih (by omega)
      set last := θ' ⟨j, Nat.lt_succ_self j⟩
      have hlast_le : last ≤ 2 * Real.pi := (hθ'rng ⟨j, Nat.lt_succ_self j⟩).2
      have hval_lo : F last ≤ ((j + 1 : ℕ) : ℝ) / (k : ℝ) * M := by
        rw [hθ'val ⟨j, Nat.lt_succ_self j⟩]
        have : ((j : ℝ) / (k : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) / (k : ℝ) := by
          gcongr; exact_mod_cast Nat.le_succ j
        exact mul_le_mul_of_nonneg_right this hM_nn
      have hval_hi : ((j + 1 : ℕ) : ℝ) / (k : ℝ) * M ≤ F (2 * Real.pi) := by
        rw [hF2pi]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle1 : ((j + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 := by
          rw [div_le_one hk_pos]; exact_mod_cast hj
        calc ((j + 1 : ℕ) : ℝ) / (k : ℝ) * M ≤ 1 * M := mul_le_mul_of_nonneg_right hle1 hM_nn
          _ = M := one_mul M
      obtain ⟨t_next, ht_rng, ht_val⟩ :=
        intermediate_value_Icc hlast_le hF_cont.continuousOn ⟨hval_lo, hval_hi⟩
      let θ : Fin (j + 2) → ℝ := Fin.snoc θ' t_next
      refine ⟨θ, ?_, ?_, ?_, ?_⟩
      · simp [θ, hθ'0]
      · intro a b hab
        by_cases ha : a.1 < j + 1 <;> by_cases hb : b.1 < j + 1
        · simp only [θ, Fin.snoc, dif_pos ha, dif_pos hb]
          exact hθ'mono (show (⟨a.1, ha⟩ : Fin (j + 1)) ≤ ⟨b.1, hb⟩ from hab)
        · simp only [θ, Fin.snoc, dif_pos ha, dif_neg hb]
          exact (hθ'mono (show (⟨a.1, ha⟩ : Fin (j + 1)) ≤ ⟨j, Nat.lt_succ_self j⟩ by
            exact Nat.le_of_lt_succ ha)).trans ht_rng.1
        · exfalso; have : b.1 < a.1 := by omega
          exact not_lt_of_ge hab this
        · simp only [θ, Fin.snoc, dif_neg ha, dif_neg hb]
          exact le_refl _
      · intro i
        by_cases hi : i.1 < j + 1
        · simp only [θ, Fin.snoc, dif_pos hi]; exact hθ'rng ⟨i.1, hi⟩
        · simp only [θ, Fin.snoc, dif_neg hi]
          exact ⟨(hθ'rng ⟨j, Nat.lt_succ_self j⟩).1.trans ht_rng.1, ht_rng.2⟩
      · intro i
        by_cases hi : i.1 < j + 1
        · simp only [θ, Fin.snoc, dif_pos hi]; exact hθ'val ⟨i.1, hi⟩
        · have hi_eq : i.1 = j + 1 := by omega
          have hi_last : i = Fin.last (j + 1) := Fin.ext hi_eq
          have hval_i : θ i = t_next := by rw [hi_last]; simp [θ]
          rw [hval_i, hi_eq]
          exact ht_val
  obtain ⟨θ₀, hθ₀0, hθ₀mono, hθ₀rng, hθ₀val⟩ := hex_seq k (le_refl k)
  -- Replace θ k with 2π so union is exact (measure unchanged since F (θ₀ k) = M = F (2π)!)
  let θ : Fin (k + 1) → ℝ := fun i => if i.1 = k then 2 * Real.pi else θ₀ i
  have hθ_0 : θ 0 = 0 := by simp [θ, show (0 : ℕ) ≠ k by omega, hθ₀0]
  have hθ_last : θ ⟨k, Nat.lt_succ_self k⟩ = 2 * Real.pi := by simp [θ]
  have hθ_mono : Monotone θ := by
    intro a b hab
    simp only [θ]
    split_ifs with ha hb hb
    · exact le_refl _
    · exfalso; exact hb (by omega)
    · exact (hθ₀rng a).2
    · exact hθ₀mono hab
  have hθ_val : ∀ i : Fin (k + 1), F (θ i) = (i.1 : ℝ) / (k : ℝ) * M := by
    intro i
    by_cases hik : i.1 = k
    · simp only [θ, if_pos hik, hF2pi, hik]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_self hk_ne, one_mul]
    · simp only [θ, if_neg hik]; exact hθ₀val i
  -- Define partition A : Fin k → Set (Fin 2 → ℝ)
  let A : Fin k → Set (Fin 2 → ℝ) := fun i =>
    if i.1 = 0 then
      {q} ∪ (angSet (θ ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩) \ angSet (θ i.castSucc))
    else
      angSet (θ ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩) \ angSet (θ i.castSucc)
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · -- MeasurableSet
    intro i
    unfold A
    split_ifs
    · exact isClosed_singleton.measurableSet.union ((hang_meas _).diff (hang_meas _))
    · exact (hang_meas _).diff (hang_meas _)
  · -- Pairwise disjoint
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have hmem_core : ∀ r : Fin k, x ∈ A r →
        (r.1 = 0 ∧ x = q) ∨
        (x ≠ q ∧ θ r.castSucc ≤ polarAngle (x - q) ∧
          polarAngle (x - q) < θ ⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩) := by
      intro r hr
      unfold A at hr
      split_ifs at hr with hr0
      · rcases hr with rfl | ⟨⟨hne, hlt⟩, hnot⟩
        · exact Or.inl ⟨hr0, rfl⟩
        · refine Or.inr ⟨hne, ?_, hlt⟩
          by_contra hlt'; push Not at hlt'
          exact hnot ⟨hne, hlt'⟩
      · rcases hr with ⟨⟨hne, hlt⟩, hnot⟩
        refine Or.inr ⟨hne, ?_, hlt⟩
        by_contra hlt'; push Not at hlt'
        exact hnot ⟨hne, hlt'⟩
    rcases hmem_core i hxi with ⟨hi0, rfl⟩ | ⟨hne, hi_lo, hi_hi⟩
    · rcases hmem_core j hxj with ⟨hj0, _⟩ | ⟨hne, _, _⟩
      · exact hij (Fin.ext (hi0.trans hj0.symm))
      · exact hne rfl
    · rcases hmem_core j hxj with ⟨_, rfl⟩ | ⟨_, hj_lo, hj_hi⟩
      · exact hne rfl
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have hle : θ ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ ≤ θ j.castSucc :=
            hθ_mono (show (⟨i.1 + 1, _⟩ : Fin (k + 1)) ≤ j.castSucc by exact hlt)
          linarith
        · have hle : θ ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩ ≤ θ i.castSucc :=
            hθ_mono (show (⟨j.1 + 1, _⟩ : Fin (k + 1)) ≤ i.castSucc by exact hgt)
          linarith
  · -- Union = univ
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxq : x = q
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [A, hxq]
    · set α := polarAngle (x - q)
      have hα_rng := polarAngle_mem_Ico (x - q)
      -- Pick largest i ∈ Fin k such that θ i ≤ α (or smallest i with α < θ (i+1))
      have hex_gt : ∃ r : ℕ, ∃ hr : r < k, α < θ ⟨r + 1, Nat.add_lt_add_right hr 1⟩ :=
        ⟨k - 1, by omega, by
          have : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
          rw [this, hθ_last]; exact hα_rng.2⟩
      set r := Nat.find hex_gt
      have hr_spec := Nat.find_spec hex_gt
      rcases hr_spec with ⟨hr_lt, hα_lt⟩
      have hr_lo : θ ⟨r, by omega⟩ ≤ α := by
        rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · have : (⟨r, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [this, hθ_0]; exact hα_rng.1
        · have hmin := Nat.find_min hex_gt (show r - 1 < r by omega)
          push Not at hmin
          have := hmin (by omega)
          have hEq : (⟨r - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [hEq] at this
      refine ⟨⟨r, hr_lt⟩, ?_⟩
      have hcore : x ∈ angSet (θ ⟨r + 1, Nat.add_lt_add_right hr_lt 1⟩) \ angSet (θ ⟨r, by omega⟩) :=
        ⟨⟨hxq, hα_lt⟩, fun h => not_lt_of_ge hr_lo h.2⟩
      unfold A
      split_ifs
      · exact Or.inr hcore
      · exact hcore
  · -- Equal measure
    intro i
    have hsub : angSet (θ i.castSucc) ⊆ angSet (θ ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩) :=
      fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 (hθ_mono (show i.castSucc ≤ ⟨i.1 + 1, _⟩ by
        change i.1 ≤ i.1 + 1; omega))⟩
    have hdiff_meas : (μ (angSet (θ ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩) \
        angSet (θ i.castSucc))).toReal = M / (k : ℝ) := by
      rw [measure_sdiff hsub (hang_meas _).nullMeasurableSet (measure_ne_top μ _),
          ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _)]
      change F (θ ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩) - F (θ i.castSucc) = M / (k : ℝ)
      rw [hθ_val, hθ_val]
      simp only [Fin.val_castSucc]
      push_cast
      ring
    unfold A
    split_ifs
    · have hEq : μ ({q} ∪ (angSet (θ ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩) \ angSet (θ i.castSucc))) =
          μ (angSet (θ ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩) \ angSet (θ i.castSucc)) := by
        refine le_antisymm ?_ (measure_mono Set.subset_union_right)
        calc μ ({q} ∪ _) ≤ μ {q} + μ _ := measure_union_le _ _
          _ = μ _ := by rw [measure_singleton_zero hnull q, zero_add]
      rw [hEq, hdiff_meas]
    · exact hdiff_meas
  · -- Non-homogeneous triples count ≤ ε * k.choose 3
    by_cases hk3 : k < 3
    · have hch : k.choose 3 = 0 := Nat.choose_eq_zero_of_lt hk3
      have hpw : ((Finset.univ : Finset (Fin k)).powersetCard 3) = ∅ := by
        ext s
        simp only [Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
        intro _ hcard
        have := (Finset.card_le_univ s).trans_eq (Fintype.card_fin k)
        omega
      simp [hpw, hch]
    push Not at hk3
    -- Define the set of overlapping opposite-cone pairs P_opp on {1, ..., k-1}
    let oppPair (a b : Fin k) : Prop :=
      1 ≤ a.1 ∧ a.1 < b.1 ∧
      θ a.castSucc + Real.pi < θ ⟨b.1 + 1, Nat.add_lt_add_right b.2 1⟩ ∧
      θ b.castSucc < θ ⟨a.1 + 1, Nat.add_lt_add_right a.2 1⟩ + Real.pi
    set Popp : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => oppPair p.1 p.2)
    -- Bound Popp.card ≤ k - 1 via injectivity of (a, b) ↦ a.1 + b.1
    have hPopp_card : Popp.card ≤ k - 1 := by
      -- Let m be the largest index in Fin k with θ m < π (if any)
      set L := (Finset.univ : Finset (Fin k)).filter (fun a => θ a.castSucc < Real.pi)
      by_cases hL : L.Nonempty
      · set m := (L.image Fin.val).max' (hL.image Fin.val)
        have hm_in : m ∈ L.image Fin.val := Finset.max'_mem _ _
        rcases Finset.mem_image.mp hm_in with ⟨am, hamL, ham_eq⟩
        have ham_lt : θ am.castSucc < Real.pi := (Finset.mem_filter.mp hamL).2
        have hmaps : ∀ p ∈ Popp, p.1.1 + p.2.1 ∈ Finset.Ico (am.1 + 1) (am.1 + k) := by
          intro p hp
          have ⟨ha1, hab, h1, _⟩ := (Finset.mem_filter.mp hp).2
          have ha_lt_pi : θ p.1.castSucc < Real.pi := by
            have hb_le : θ ⟨p.2.1 + 1, Nat.add_lt_add_right p.2.2 1⟩ ≤ 2 * Real.pi := by
              rw [← hθ_last]
              exact hθ_mono (show (⟨p.2.1 + 1, _⟩ : Fin (k + 1)) ≤ ⟨k, _⟩ by
                change p.2.1 + 1 ≤ k; omega)
            linarith
          have ha_le_m : p.1.1 ≤ am.1 := by
            rw [ham_eq]
            exact Finset.le_max' (L.image Fin.val) p.1.1
              (Finset.mem_image_of_mem Fin.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lt_pi⟩))
          have hm_le_b : am.1 ≤ p.2.1 := by
            by_contra hlt; push Not at hlt
            have hb1_le : θ ⟨p.2.1 + 1, Nat.add_lt_add_right p.2.2 1⟩ ≤ θ am.castSucc :=
              hθ_mono (show (⟨p.2.1 + 1, _⟩ : Fin (k + 1)) ≤ am.castSucc by
                change p.2.1 + 1 ≤ am.1; omega)
            have ha_nn : 0 ≤ θ p.1.castSucc := by
              rw [← hθ_0]; exact hθ_mono (Fin.zero_le _)
            linarith
          rw [Finset.mem_Ico]
          exact ⟨by omega, by omega⟩
        have hinj : Set.InjOn (fun p : Fin k × Fin k => p.1.1 + p.2.1) (Popp : Set (Fin k × Fin k)) := by
          intro p₁ hp₁ p₂ hp₂ hsum
          dsimp only at hsum
          have ⟨_, _, h1a, h1b⟩ := (Finset.mem_filter.mp hp₁).2
          have ⟨_, _, h2a, h2b⟩ := (Finset.mem_filter.mp hp₂).2
          have ha_eq : p₁.1 = p₂.1 := by
            rcases lt_trichotomy p₁.1.1 p₂.1.1 with hlt | heq | hgt
            · exfalso
              have hb_gt : p₂.2.1 < p₁.2.1 := by omega
              have hle1 : θ ⟨p₁.1.1 + 1, Nat.add_lt_add_right p₁.1.2 1⟩ ≤ θ p₂.1.castSucc :=
                hθ_mono (show (⟨p₁.1.1 + 1, _⟩ : Fin (k + 1)) ≤ p₂.1.castSucc by exact hlt)
              have hle2 : θ ⟨p₂.2.1 + 1, Nat.add_lt_add_right p₂.2.2 1⟩ ≤ θ p₁.2.castSucc :=
                hθ_mono (show (⟨p₂.2.1 + 1, _⟩ : Fin (k + 1)) ≤ p₁.2.castSucc by exact hb_gt)
              linarith
            · exact Fin.ext heq
            · exfalso
              have hb_lt : p₁.2.1 < p₂.2.1 := by omega
              have hle1 : θ ⟨p₂.1.1 + 1, Nat.add_lt_add_right p₂.1.2 1⟩ ≤ θ p₁.1.castSucc :=
                hθ_mono (show (⟨p₂.1.1 + 1, _⟩ : Fin (k + 1)) ≤ p₁.1.castSucc by exact hgt)
              have hle2 : θ ⟨p₁.2.1 + 1, Nat.add_lt_add_right p₁.2.2 1⟩ ≤ θ p₂.2.castSucc :=
                hθ_mono (show (⟨p₁.2.1 + 1, _⟩ : Fin (k + 1)) ≤ p₂.2.castSucc by exact hb_lt)
              linarith
          have hb_eq : p₁.2 = p₂.2 := Fin.ext (by
            have : p₁.1.1 = p₂.1.1 := congrArg Fin.val ha_eq
            omega)
          exact Prod.ext ha_eq hb_eq
        calc Popp.card ≤ (Finset.Ico (am.1 + 1) (am.1 + k)).card :=
              Finset.card_le_card_of_injOn (fun p => p.1.1 + p.2.1) hmaps hinj
          _ = k - 1 := by rw [Nat.card_Ico]; omega
      · -- L is empty, impossible since θ 0 = 0 < π, so Popp = ∅ anyway
        exfalso
        exact hL ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : (⟨0, by omega⟩ : Fin k).castSucc = 0 := rfl
          rw [this, hθ_0]; exact Real.pi_pos⟩⟩
    -- Every non-homogeneous 3-subset I either contains 0 or contains some (a, b) ∈ Popp
    set Bad := ((Finset.univ : Finset (Fin k)).powersetCard 3).filter (fun I => ¬ IsHomogeneousSub q A I)
    set Bad0 := ((Finset.univ : Finset (Fin k)).powersetCard 3).filter (fun I => (⟨0, by omega⟩ : Fin k) ∈ I)
    set Bad1 := Popp.biUnion (fun p =>
      ((Finset.univ : Finset (Fin k)).filter (fun c => 1 ≤ c.1 ∧ c ≠ p.1 ∧ c ≠ p.2)).image
        (fun c => ({p.1, p.2, c} : Finset (Fin k))))
    have hBad_sub : Bad ⊆ Bad0 ∪ Bad1 := by
      intro I hI
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
      rcases hI with ⟨⟨_, hIcard⟩, hnotHom⟩
      by_cases h0I : (⟨0, by omega⟩ : Fin k) ∈ I
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩, h0I⟩)
      · apply Finset.mem_union_right
        -- Write I = {i0, i1, i2} with 1 ≤ i0 < i1 < i2
        have h3 : ∃ a b c : Fin k, a.1 < b.1 ∧ b.1 < c.1 ∧ I = {a, b, c} := by
          obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hIcard
          have hne_val : ∀ u v : Fin k, u ≠ v → u.1 < v.1 ∨ v.1 < u.1 :=
            fun u v huv => lt_or_gt_of_ne (Fin.val_ne_of_ne huv)
          rcases hne_val x y hxy with h1 | h1 <;>
            rcases hne_val y z hyz with h2 | h2 <;>
            rcases hne_val x z hxz with h3 | h3
          · exact ⟨x, y, z, h1, h2, rfl⟩
          · omega
          · exact ⟨x, z, y, h3, h2, by ext u; simp; tauto⟩
          · exact ⟨z, x, y, h3, h1, by ext u; simp; tauto⟩
          · exact ⟨y, x, z, h1, h3, by ext u; simp; tauto⟩
          · exact ⟨y, z, x, h2, h3, by ext u; simp; tauto⟩
          · omega
          · exact ⟨z, y, x, h2, h1, by ext u; simp; tauto⟩
        rcases h3 with ⟨a, b, c, hab, hbc, rfl⟩
        have ha1 : 1 ≤ a.1 := by
          by_contra hlt; push Not at hlt
          have : a = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          exact h0I (by simp [this])
        have hb1 : 1 ≤ b.1 := by omega
        have hc1 : 1 ≤ c.1 := by omega
        -- Since ¬ IsHomogeneousSub q A {a, b, c}, there exist v, w ∈ A a × A b × A c with q ∈ conv v and q ∉ conv w
        have hnotAll : ∃ v : ({a, b, c} : Finset (Fin k)) → (Fin 2 → ℝ),
            (∀ i, v i ∈ A i.1) ∧ q ∈ convexHull ℝ (Set.range v) := by
          by_contra h; push Not at h; exact hnotHom (Or.inr h)
        have hnotNone : ∃ w : ({a, b, c} : Finset (Fin k)) → (Fin 2 → ℝ),
            (∀ i, w i ∈ A i.1) ∧ q ∉ convexHull ℝ (Set.range w) := by
          by_contra h; push Not at h; exact hnotHom (Or.inl h)
        rcases hnotAll with ⟨v, hvA, hvq⟩
        rcases hnotNone with ⟨w, hwA, hwq⟩
        -- Extract the 3 points and their polar angle bounds
        have hA_ang : ∀ r : Fin k, 1 ≤ r.1 → ∀ x ∈ A r,
            x ≠ q ∧ θ r.castSucc ≤ polarAngle (x - q) ∧
              polarAngle (x - q) < θ ⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ := by
          intro r hr1 x hx
          unfold A at hx
          rw [if_neg (by omega)] at hx
          refine ⟨hx.1.1, ?_, hx.1.2⟩
          by_contra hlt; push Not at hlt
          exact hx.2 ⟨hx.1.1, hlt⟩
        have ha_in : a ∈ ({a, b, c} : Finset (Fin k)) := by simp
        have hb_in : b ∈ ({a, b, c} : Finset (Fin k)) := by simp
        have hc_in : c ∈ ({a, b, c} : Finset (Fin k)) := by simp
        set va := v ⟨a, ha_in⟩; set vb := v ⟨b, hb_in⟩; set vc := v ⟨c, hc_in⟩
        set wa := w ⟨a, ha_in⟩; set wb := w ⟨b, hb_in⟩; set wc := w ⟨c, hc_in⟩
        have hva := hA_ang a ha1 va (hvA ⟨a, ha_in⟩)
        have hvb := hA_ang b hb1 vb (hvA ⟨b, hb_in⟩)
        have hvc := hA_ang c hc1 vc (hvA ⟨c, hc_in⟩)
        have hwa := hA_ang a ha1 wa (hwA ⟨a, ha_in⟩)
        have hwb := hA_ang b hb1 wb (hwA ⟨b, hb_in⟩)
        have hwc := hA_ang c hc1 wc (hwA ⟨c, hc_in⟩)
        have hθ_ab : θ ⟨a.1 + 1, Nat.add_lt_add_right a.2 1⟩ ≤ θ b.castSucc :=
          hθ_mono (show (⟨a.1 + 1, _⟩ : Fin (k + 1)) ≤ b.castSucc by exact hab)
        have hθ_bc : θ ⟨b.1 + 1, Nat.add_lt_add_right b.2 1⟩ ≤ θ c.castSucc :=
          hθ_mono (show (⟨b.1 + 1, _⟩ : Fin (k + 1)) ≤ c.castSucc by exact hbc)
        have hrange_v : Set.range v = {va, vb, vc} := by
          ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.exists,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨r, rfl | rfl | rfl, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨a, Or.inl rfl, rfl⟩
            · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
            · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩
        have hrange_w : Set.range w = {wa, wb, wc} := by
          ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.exists,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨r, rfl | rfl | rfl, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨a, Or.inl rfl, rfl⟩
            · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
            · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩
        rw [hrange_v] at hvq
        rw [hrange_w] at hwq
        have hv_ang := (mem_convexHull_three_iff_angles hva.1 hvb.1 hvc.1
          (by linarith) (by linarith)).mp hvq
        have hw_ang : ¬ (polarAngle (wb - q) - polarAngle (wa - q) ≤ Real.pi ∧
            polarAngle (wc - q) - polarAngle (wb - q) ≤ Real.pi ∧
            Real.pi ≤ polarAngle (wc - q) - polarAngle (wa - q)) := fun h =>
          hwq ((mem_convexHull_three_iff_angles hwa.1 hwb.1 hwc.1
            (by linarith) (by linarith)).mpr h)
        -- One of the 3 inequalities fails for w while holding for v → overlapping opposite pair!
        have hac : a.1 < c.1 := lt_trans hab hbc
        have hca_ne : c ≠ a := Fin.ne_of_gt hac
        have hcb_ne : c ≠ b := Fin.ne_of_gt hbc
        have hab_ne : a ≠ b := Fin.ne_of_lt hab
        have hac_ne : a ≠ c := Fin.ne_of_lt hac
        have hba_ne : b ≠ a := Fin.ne_of_gt hab
        have hbc_ne : b ≠ c := Fin.ne_of_lt hbc
        by_cases h1 : Real.pi < polarAngle (wb - q) - polarAngle (wa - q)
        · -- (a, b) ∈ Popp
          have hab_opp : (a, b) ∈ Popp := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨ha1, hab, by linarith, by linarith⟩⟩
          exact Finset.mem_biUnion.mpr ⟨(a, b), hab_opp, Finset.mem_image.mpr
            ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hc1, hca_ne, hcb_ne⟩⟩, rfl⟩⟩
        · by_cases h2 : Real.pi < polarAngle (wc - q) - polarAngle (wb - q)
          · -- (b, c) ∈ Popp
            have hbc_opp : (b, c) ∈ Popp := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨hb1, hbc, by linarith, by linarith⟩⟩
            have hset_eq : ({b, c, a} : Finset (Fin k)) = {a, b, c} := by
              have h1 : ({c, a} : Finset (Fin k)) = {a, c} := Finset.pair_comm c a
              calc ({b, c, a} : Finset (Fin k)) = insert b ({c, a} : Finset (Fin k)) := rfl
                _ = insert b ({a, c} : Finset (Fin k)) := by rw [h1]
                _ = insert a ({b, c} : Finset (Fin k)) := Finset.insert_comm b a _
            exact Finset.mem_biUnion.mpr ⟨(b, c), hbc_opp, Finset.mem_image.mpr
              ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ha1, hab_ne, hac_ne⟩⟩, hset_eq⟩⟩
          · -- polarAngle (wc - q) - polarAngle (wa - q) < π → (a, c) ∈ Popp
            have h3 : polarAngle (wc - q) - polarAngle (wa - q) < Real.pi := by
              push Not at h1 h2
              by_contra hge; push Not at hge
              exact hw_ang ⟨h1, h2, hge⟩
            have hac_opp : (a, c) ∈ Popp := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨ha1, hac, by linarith, by linarith⟩⟩
            have hset_eq : ({a, c, b} : Finset (Fin k)) = {a, b, c} :=
              congrArg (insert a) (Finset.pair_comm c b)
            exact Finset.mem_biUnion.mpr ⟨(a, c), hac_opp, Finset.mem_image.mpr
              ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hb1, hba_ne, hbc_ne⟩⟩, hset_eq⟩⟩
    -- Count |Bad0| = (k - 1).choose 2 and |Bad1| ≤ Popp.card * (k - 3)
    have hBad0_card : Bad0.card ≤ (k - 1).choose 2 := by
      let S0 := (Finset.univ : Finset (Fin k)).erase ⟨0, by omega⟩
      have hsub0 : Bad0 ⊆ (S0.powersetCard 2).image (insert ⟨0, by omega⟩) := by
        intro I hI
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
        rw [Finset.mem_image]
        refine ⟨I.erase ⟨0, by omega⟩, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase hI.2⟩
        · intro x hx; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
        · rw [Finset.card_erase_of_mem hI.2, hI.1.2]
      calc Bad0.card ≤ ((S0.powersetCard 2).image (insert ⟨0, by omega⟩)).card :=
            Finset.card_le_card hsub0
        _ ≤ (S0.powersetCard 2).card := Finset.card_image_le
        _ = (k - 1).choose 2 := by
            rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]
    have hBad1_card : Bad1.card ≤ (k - 1) * (k - 3) := by
      have hbi : Bad1.card ≤ ∑ p ∈ Popp, (((Finset.univ : Finset (Fin k)).filter
          (fun c => 1 ≤ c.1 ∧ c ≠ p.1 ∧ c ≠ p.2)).image
            (fun c => ({p.1, p.2, c} : Finset (Fin k)))).card := Finset.card_biUnion_le
      calc Bad1.card
          ≤ ∑ p ∈ Popp, (((Finset.univ : Finset (Fin k)).filter
              (fun c => 1 ≤ c.1 ∧ c ≠ p.1 ∧ c ≠ p.2)).image (fun c => ({p.1, p.2, c} : Finset (Fin k)))).card := hbi
        _ ≤ ∑ p ∈ Popp, ((Finset.univ : Finset (Fin k)).filter
              (fun c => 1 ≤ c.1 ∧ c ≠ p.1 ∧ c ≠ p.2)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ _p ∈ Popp, (k - 3) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have ⟨ha1, hab, _, _⟩ := (Finset.mem_filter.mp hp).2
            have hdisj : ({⟨0, by omega⟩, p.1, p.2} : Finset (Fin k)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair (Fin.ne_of_lt hab)]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                     fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            have hsub_c : (Finset.univ : Finset (Fin k)).filter (fun c => 1 ≤ c.1 ∧ c ≠ p.1 ∧ c ≠ p.2) ⊆
                Finset.univ \ ({⟨0, by omega⟩, p.1, p.2} : Finset (Fin k)) := by
              intro c hc
              have ⟨hc1, hcp1, hcp2⟩ := (Finset.mem_filter.mp hc).2
              rw [Finset.mem_sdiff]
              refine ⟨Finset.mem_univ _, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, hcp1, hcp2⟩
            calc ((Finset.univ : Finset (Fin k)).filter _).card
                ≤ (Finset.univ \ ({⟨0, by omega⟩, p.1, p.2} : Finset (Fin k))).card :=
                  Finset.card_le_card hsub_c
              _ = k - 3 := by
                  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hdisj]
        _ = Popp.card * (k - 3) := by simp
        _ ≤ (k - 1) * (k - 3) := Nat.mul_le_mul_right _ hPopp_card
    have hBad_nat : Bad.card ≤ (k - 1).choose 2 + (k - 1) * (k - 3) :=
      (Finset.card_le_card hBad_sub).trans ((Finset.card_union_le _ _).trans (add_le_add hBad0_card hBad1_card))
    -- Pure algebra: (k-1).choose 2 + (k-1)*(k-3) ≤ 2 * k * (k - 2) and 12 / (k - 1) ≤ ε
    have hch2 : 2 * (k - 1).choose 2 = (k - 1) * (k - 2) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose (k - 1) 2
      have hdesc : (k - 1).descFactorial 2 = (k - 1) * (k - 2) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one]
        have : k - 1 - 1 = k - 2 := by omega
        rw [this, mul_comm]
      have hfac2 : (2 : ℕ).factorial = 2 := by decide
      rw [hdesc, hfac2] at h1
      exact h1.symm
    have hch3 : 6 * k.choose 3 = k * (k - 1) * (k - 2) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose k 3
      have hdesc : k.descFactorial 3 = k * (k - 1) * (k - 2) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
        ring
      have hfac3 : (3 : ℕ).factorial = 6 := by decide
      rw [hdesc, hfac3] at h1
      exact h1.symm
    have hbound_nat : Bad.card * (k - 1) ≤ 12 * k.choose 3 := by
      have h2Bad : 2 * Bad.card ≤ (k - 1) * (k - 2) + 2 * ((k - 1) * (k - 3)) := by
        calc 2 * Bad.card ≤ 2 * ((k - 1).choose 2 + (k - 1) * (k - 3)) :=
              Nat.mul_le_mul_left 2 hBad_nat
          _ = 2 * (k - 1).choose 2 + 2 * ((k - 1) * (k - 3)) := by ring
          _ = (k - 1) * (k - 2) + 2 * ((k - 1) * (k - 3)) := by rw [hch2]
      have hquad : (k - 1) * (k - 2) + 2 * ((k - 1) * (k - 3)) ≤ 2 * (2 * k * (k - 2)) := by
        zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega]
        have hkZ : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk3
        nlinarith
      have hBad_le : Bad.card ≤ 2 * k * (k - 2) := by
        have := h2Bad.trans hquad
        exact Nat.le_of_mul_le_mul_left this (by norm_num)
      calc Bad.card * (k - 1) ≤ (2 * k * (k - 2)) * (k - 1) := Nat.mul_le_mul_right _ hBad_le
        _ = 2 * (k * (k - 1) * (k - 2)) := by ring
        _ = 2 * (6 * k.choose 3) := by rw [← hch3]
        _ = 12 * k.choose 3 := by ring
    have hboundR : (Bad.card : ℝ) * ((k : ℝ) - 1) ≤ 12 * (k.choose 3 : ℝ) := by
      have h1 : ((Bad.card * (k - 1) : ℕ) : ℝ) ≤ ((12 * k.choose 3 : ℕ) : ℝ) := by
        exact_mod_cast hbound_nat
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul] at h1
      simpa using h1
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    have h12_le : 12 ≤ ε * ((k : ℝ) - 1) := by
      have h1 : 12 / ε ≤ (k : ℝ) - 1 := by linarith
      have := (div_le_iff₀ hε).mp h1
      linarith
    have hmul : (Bad.card : ℝ) * ((k : ℝ) - 1) ≤ ε * (k.choose 3 : ℝ) * ((k : ℝ) - 1) := by
      calc (Bad.card : ℝ) * ((k : ℝ) - 1)
          ≤ 12 * (k.choose 3 : ℝ) := hboundR
        _ ≤ (ε * ((k : ℝ) - 1)) * (k.choose 3 : ℝ) :=
            mul_le_mul_of_nonneg_right h12_le (Nat.cast_nonneg _)
        _ = ε * (k.choose 3 : ℝ) * ((k : ℝ) - 1) := by ring
    exact le_of_mul_le_mul_right hmul hk1_pos

/-- Lemma 7.4 (homogeneous large subsets for hyperplane-null measures). -/
def claim_25 : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
    ∃ c : ℝ, 0 < c ∧
      ∀ (μ : Measure (Fin d → ℝ)), IsFiniteMeasure μ → HyperplaneNull μ →
        ∀ (S : Fin (d + 1) → Set (Fin d → ℝ)), (∀ i, MeasurableSet (S i)) →
          ∀ (q : Fin d → ℝ),
            ∃ Y : Fin (d + 1) → Set (Fin d → ℝ),
              (∀ i, MeasurableSet (Y i)) ∧
              (∀ i, Y i ⊆ S i) ∧
              (∀ i, c * (μ (S i)).toReal ≤ (μ (Y i)).toReal) ∧
              IsHomogeneousPt q Y

/-! Part 1: Affine functionals and Vertex-Tuple Recursive Vertical Decomposition -/

abbrev AffFun (m : ℕ) := (Fin m → ℝ) × ℝ

def evalAff {m : ℕ} (h : AffFun m) (u : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, h.1 j * u j) + h.2

lemma measurable_evalAff {m : ℕ} :
    Measurable (fun p : AffFun m × (Fin m → ℝ) => evalAff p.1 p.2) := by
  have hcont : Continuous (fun p : AffFun m × (Fin m → ℝ) => evalAff p.1 p.2) := by
    unfold evalAff
    fun_prop
  exact hcont.measurable

def Splits {m : ℕ} (h : AffFun m) (V : Fin (2 ^ m) → (Fin m → ℝ)) : Prop :=
  (∃ k₁ : Fin (2 ^ m), evalAff h (V k₁) < 0) ∧
  (∃ k₂ : Fin (2 ^ m), 0 < evalAff h (V k₂))

def openBox (m : ℕ) (R : ℝ) : Set (Fin m → ℝ) :=
  {u | ∀ j : Fin m, -R < u j ∧ u j < R}

lemma measurableSet_openBox (m : ℕ) (R : ℝ) : MeasurableSet (openBox m R) := by
  have : openBox m R = ⋂ j : Fin m, ({u : Fin m → ℝ | -R < u j} ∩ {u | u j < R}) := by
    ext u; simp [openBox]
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  exact (measurableSet_lt measurable_const (measurable_pi_apply j)).inter
    (measurableSet_lt (measurable_pi_apply j) measurable_const)

def constAff (m : ℕ) (c : ℝ) : AffFun m := (0, c)

@[simp] lemma evalAff_constAff {m : ℕ} (c : ℝ) (u : Fin m → ℝ) :
    evalAff (constAff m c) u = c := by
  simp [evalAff, constAff]

noncomputable def solveLast {m : ℕ} (h : AffFun (m + 1)) : AffFun m :=
  (fun j => -h.1 j.castSucc / h.1 (Fin.last m), -h.2 / h.1 (Fin.last m))

lemma evalAff_eq_mul_sub_solveLast {m : ℕ} (h : AffFun (m + 1))
    (hlast : h.1 (Fin.last m) ≠ 0) (u : Fin (m + 1) → ℝ) :
    evalAff h u = h.1 (Fin.last m) * (u (Fin.last m) - evalAff (solveLast h) (Fin.init u)) := by
  unfold evalAff solveLast
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.init_def]
  have hsum : h.1 (Fin.last m) *
      ∑ j : Fin m, (-h.1 j.castSucc / h.1 (Fin.last m)) * u j.castSucc =
      -(∑ j : Fin m, h.1 j.castSucc * u j.castSucc) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hlast]
  have hconst : h.1 (Fin.last m) * (-h.2 / h.1 (Fin.last m)) = -h.2 := by
    field_simp [hlast]
  linarith

noncomputable def fSet {m : ℕ} (R : ℝ) (H : Finset (AffFun (m + 1))) : Finset (AffFun m) :=
  {constAff m (-R), constAff m R} ∪
    (H.filter (fun h => h.1 (Fin.last m) ≠ 0)).image solveLast

lemma fSet_mono {m : ℕ} (R : ℝ) {H₁ H₂ : Finset (AffFun (m + 1))} (hsub : H₁ ⊆ H₂) :
    fSet R H₁ ⊆ fSet R H₂ := by
  unfold fSet
  refine Finset.union_subset_union_right ?_
  refine Finset.image_subset_image ?_
  intro h hh
  exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hh).1, (Finset.mem_filter.mp hh).2⟩

lemma fSet_card_le {m : ℕ} (R : ℝ) (H : Finset (AffFun (m + 1))) :
    (fSet R H).card ≤ H.card + 2 := by
  unfold fSet
  have h1 := Finset.card_union_le ({constAff m (-R), constAff m R} : Finset (AffFun m))
    ((H.filter (fun h => h.1 (Fin.last m) ≠ 0)).image solveLast)
  have h2 : ({constAff m (-R), constAff m R} : Finset (AffFun m)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have h3 : ((H.filter (fun h => h.1 (Fin.last m) ≠ 0)).image solveLast).card ≤ H.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  omega

noncomputable def projH {m : ℕ} (R : ℝ) (H : Finset (AffFun (m + 1))) : Finset (AffFun m) :=
  ((H.filter (fun h => h.1 (Fin.last m) = 0)).image (fun h => (Fin.init h.1, h.2)) ∪
    ((fSet R H ×ˢ fSet R H).image (fun p => (p.1.1 - p.2.1, p.1.2 - p.2.2)))).filter
      (fun g => g.1 ≠ 0)

lemma projH_mono {m : ℕ} (R : ℝ) {H₁ H₂ : Finset (AffFun (m + 1))} (hsub : H₁ ⊆ H₂) :
    projH R H₁ ⊆ projH R H₂ := by
  unfold projH
  refine Finset.filter_subset_filter _ ?_
  refine Finset.union_subset_union ?_ ?_
  · refine Finset.image_subset_image ?_
    intro h hh
    exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hh).1, (Finset.mem_filter.mp hh).2⟩
  · refine Finset.image_subset_image ?_
    exact Finset.product_subset_product (fSet_mono R hsub) (fSet_mono R hsub)

lemma projH_card_le {m : ℕ} (R : ℝ) (H : Finset (AffFun (m + 1))) :
    (projH R H).card ≤ H.card + (H.card + 2) ^ 2 := by
  unfold projH
  set A := (H.filter (fun h => h.1 (Fin.last m) = 0)).image (fun h => (Fin.init h.1, h.2))
  set B := (fSet R H ×ˢ fSet R H).image (fun p => (p.1.1 - p.2.1, p.1.2 - p.2.2))
  have h1 : ((A ∪ B).filter (fun g : AffFun m => g.1 ≠ 0)).card ≤ (A ∪ B).card :=
    Finset.card_filter_le (A ∪ B) _
  have h2 := Finset.card_union_le A B
  have h3 : A.card ≤ H.card := Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have h4 : B.card ≤ (H.card + 2) ^ 2 := by
    calc B.card ≤ (fSet R H ×ˢ fSet R H).card := Finset.card_image_le
      _ = (fSet R H).card * (fSet R H).card := Finset.card_product _ _
      _ ≤ (H.card + 2) * (H.card + 2) := Nat.mul_le_mul (fSet_card_le R H) (fSet_card_le R H)
      _ = (H.card + 2) ^ 2 := by ring
  omega

def BadSet : ∀ (m : ℕ), ℝ → Finset (AffFun m) → Set (Fin m → ℝ)
  | 0, _, _ => ∅
  | m + 1, R, H =>
      (⋃ h ∈ H.filter (fun h => h.1 ≠ 0), {u : Fin (m + 1) → ℝ | evalAff h u = 0}) ∪
      {u : Fin (m + 1) → ℝ | Fin.init u ∈ BadSet m R (projH R H)}

lemma BadSet_mono : ∀ {m : ℕ} (R : ℝ) {H₁ H₂ : Finset (AffFun m)},
    H₁ ⊆ H₂ → BadSet m R H₁ ⊆ BadSet m R H₂
  | 0, _, _, _, _ => Set.Subset.rfl
  | m + 1, R, H₁, H₂, hsub => by
    refine Set.union_subset_union ?_ ?_
    · refine Set.biUnion_subset_biUnion_left ?_
      intro h hh
      exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hh).1, (Finset.mem_filter.mp hh).2⟩
    · intro u hu
      exact BadSet_mono R (projH_mono R hsub) hu

lemma measurableSet_BadSet : ∀ (m : ℕ) (R : ℝ) (H : Finset (AffFun m)),
    MeasurableSet (BadSet m R H)
  | 0, _, _ => MeasurableSet.empty
  | m + 1, R, H => by
    refine MeasurableSet.union ?_ ?_
    · refine Finset.measurableSet_biUnion _ fun h _ => ?_
      have hcont : Continuous (fun u : Fin (m + 1) → ℝ => evalAff h u) := by
        unfold evalAff; fun_prop
      exact isClosed_eq hcont continuous_const |>.measurableSet
    · have hinit : Measurable (Fin.init : (Fin (m + 1) → ℝ) → (Fin m → ℝ)) :=
        measurable_pi_iff.mpr fun j => measurable_pi_apply j.castSucc
      exact (measurableSet_BadSet m R (projH R H)).preimage hinit

lemma hyperplaneNull_map_init {m : ℕ} {μ : Measure (Fin (m + 1) → ℝ)}
    (hnull : HyperplaneNull μ) :
    HyperplaneNull (μ.map (Fin.init : (Fin (m + 1) → ℝ) → (Fin m → ℝ))) := by
  intro f c hf
  have hinit_meas : Measurable (Fin.init : (Fin (m + 1) → ℝ) → (Fin m → ℝ)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply j.castSucc
  have hmeas_set : MeasurableSet {x : Fin m → ℝ | f x = c} :=
    (isClosed_eq f.continuous_of_finiteDimensional continuous_const).measurableSet
  rw [Measure.map_apply hinit_meas hmeas_set]
  let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := Fin.init
      map_add' := fun u v => by ext j; rfl
      map_smul' := fun r u => by ext j; rfl }
  have hne : f.comp L ≠ 0 := by
    intro h0
    apply hf
    refine LinearMap.ext fun x => ?_
    have := congrArg (fun φ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ => φ (Fin.snoc x 0)) h0
    simpa [L] using this
  exact hnull (f.comp L) c hne

lemma measure_BadSet_zero : ∀ {m : ℕ} (R : ℝ) (H : Finset (AffFun m))
    {μ : Measure (Fin m → ℝ)}, HyperplaneNull μ → μ (BadSet m R H) = 0
  | 0, _, _, _, _ => by simp [BadSet]
  | m + 1, R, H, μ, hnull => by
    unfold BadSet
    refine measure_union_null ?_ ?_
    · simp only [← Finset.mem_coe]
      rw [measure_biUnion_null_iff (Finset.countable_toSet _)]
      intro h hh
      have hhne : h.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hh)).2
      let f : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun u => ∑ j : Fin (m + 1), h.1 j * u j
          map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r u => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring }
      have hf_ne : f ≠ 0 := by
        intro h0
        apply hhne
        ext j
        have := congrArg (fun φ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ => φ (Pi.single j 1)) h0
        simpa [f, Pi.single_apply] using this
      have hEq : {u : Fin (m + 1) → ℝ | evalAff h u = 0} = {u | f u = -h.2} := by
        ext u; simp only [Set.mem_ofPred_eq, evalAff, f, LinearMap.coe_mk, AddHom.coe_mk]
        constructor <;> intro heq <;> linarith
      rw [hEq]
      exact hnull f (-h.2) hf_ne
    · have hinit_meas : Measurable (Fin.init : (Fin (m + 1) → ℝ) → (Fin m → ℝ)) :=
        measurable_pi_iff.mpr fun j => measurable_pi_apply j.castSucc
      have h1 := measure_BadSet_zero R (projH R H) (hyperplaneNull_map_init hnull)
      rwa [Measure.map_apply hinit_meas (measurableSet_BadSet m R (projH R H))] at h1

lemma fSet_distinct_on_good {m : ℕ} {R : ℝ} {H : Finset (AffFun (m + 1))}
    {u : Fin (m + 1) → ℝ} (hgood : u ∉ BadSet (m + 1) R H)
    {φ₁ φ₂ : AffFun m} (h1 : φ₁ ∈ fSet R H) (h2 : φ₂ ∈ fSet R H)
    (heq : evalAff φ₁ (Fin.init u) = evalAff φ₂ (Fin.init u)) : φ₁ = φ₂ := by
  by_contra hne
  by_cases hlin : φ₁.1 = φ₂.1
  · have hc_ne : φ₁.2 ≠ φ₂.2 := fun hc => hne (Prod.ext hlin hc)
    simp only [evalAff, hlin] at heq
    exact hc_ne (add_left_cancel heq)
  · have hdiff_in : (φ₁.1 - φ₂.1, φ₁.2 - φ₂.2) ∈ projH R H := by
      unfold projH
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(φ₁, φ₂), Finset.mem_product.mpr ⟨h1, h2⟩, rfl⟩),
        sub_ne_zero.mpr hlin⟩
    have hdiff_zero : evalAff (φ₁.1 - φ₂.1, φ₁.2 - φ₂.2) (Fin.init u) = 0 := by
      simp only [evalAff, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have : evalAff φ₁ (Fin.init u) - evalAff φ₂ (Fin.init u) = 0 := sub_eq_zero.mpr heq
      unfold evalAff at this
      linarith
    have hinit_notBad : Fin.init u ∉ BadSet m R (projH R H) := fun hbad =>
      hgood (Set.mem_union_right _ hbad)
    cases m with
    | zero =>
      exact hlin (Subsingleton.elim _ _)
    | succ m' =>
      apply hinit_notBad
      refine Set.mem_union_left _ ?_
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hdiff_in, sub_ne_zero.mpr hlin⟩) hdiff_zero

-- Helper to pick floor / ceiling in fSet R H
noncomputable def pickFloor {m : ℕ} (R : ℝ) (H : Finset (AffFun (m + 1)))
    (u' : Fin m → ℝ) (t : ℝ) : AffFun m :=
  let S := (fSet R H).filter (fun φ => evalAff φ u' < t)
  if hS : S.Nonempty then
    (S.exists_max_image (fun φ => evalAff φ u') hS).choose
  else constAff m (-R)

noncomputable def pickCeil {m : ℕ} (R : ℝ) (H : Finset (AffFun (m + 1)))
    (u' : Fin m → ℝ) (t : ℝ) : AffFun m :=
  let S := (fSet R H).filter (fun φ => t < evalAff φ u')
  if hS : S.Nonempty then
    (S.exists_min_image (fun φ => evalAff φ u') hS).choose
  else constAff m R

lemma pickFloor_spec {m : ℕ} {R : ℝ} {H : Finset (AffFun (m + 1))}
    (u' : Fin m → ℝ) {t : ℝ} (ht : -R < t) :
    pickFloor R H u' t ∈ fSet R H ∧
    evalAff (pickFloor R H u' t) u' < t ∧
    ∀ φ ∈ fSet R H, evalAff φ u' < t → evalAff φ u' ≤ evalAff (pickFloor R H u' t) u' := by
  have hS : ((fSet R H).filter (fun φ => evalAff φ u' < t)).Nonempty :=
    ⟨constAff m (-R), Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), by simpa using ht⟩⟩
  unfold pickFloor
  dsimp only
  rw [dite_eq_left hS]
  have hspec := ((fSet R H).filter (fun φ => evalAff φ u' < t) |>.exists_max_image
    (fun φ => evalAff φ u') hS).choose_spec
  exact ⟨(Finset.mem_filter.mp hspec.1).1, (Finset.mem_filter.mp hspec.1).2,
    fun φ hφ hlt => hspec.2 φ (Finset.mem_filter.mpr ⟨hφ, hlt⟩)⟩

lemma pickCeil_spec {m : ℕ} {R : ℝ} {H : Finset (AffFun (m + 1))}
    (u' : Fin m → ℝ) {t : ℝ} (ht : t < R) :
    pickCeil R H u' t ∈ fSet R H ∧
    t < evalAff (pickCeil R H u' t) u' ∧
    ∀ φ ∈ fSet R H, t < evalAff φ u' → evalAff (pickCeil R H u' t) u' ≤ evalAff φ u' := by
  have hS : ((fSet R H).filter (fun φ => t < evalAff φ u')).Nonempty :=
    ⟨constAff m R, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), by simpa using ht⟩⟩
  unfold pickCeil
  dsimp only
  rw [dite_eq_left hS]
  have hspec := ((fSet R H).filter (fun φ => t < evalAff φ u') |>.exists_min_image
    (fun φ => evalAff φ u') hS).choose_spec
  exact ⟨(Finset.mem_filter.mp hspec.1).1, (Finset.mem_filter.mp hspec.1).2,
    fun φ hφ hlt => hspec.2 φ (Finset.mem_filter.mpr ⟨hφ, hlt⟩)⟩

lemma sub_pow_lt {m : ℕ} (k : Fin (2 ^ (m + 1))) (hk : ¬ k.1 < 2 ^ m) :
    k.1 - 2 ^ m < 2 ^ m := by
  have h1 : k.1 < 2 ^ (m + 1) := k.2
  have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  omega

def combineVerts {m : ℕ} (W : Fin (2 ^ m) → (Fin m → ℝ)) (φ_lo φ_hi : AffFun m) :
    Fin (2 ^ (m + 1)) → (Fin (m + 1) → ℝ) :=
  fun k =>
    if hk : k.1 < 2 ^ m then
      Fin.snoc (W ⟨k.1, hk⟩) (evalAff φ_lo (W ⟨k.1, hk⟩))
    else
      Fin.snoc (W ⟨k.1 - 2 ^ m, sub_pow_lt k hk⟩) (evalAff φ_hi (W ⟨k.1 - 2 ^ m, sub_pow_lt k hk⟩))

noncomputable def vertDecomp : ∀ (m : ℕ), ℝ → Finset (AffFun m) → (Fin m → ℝ) →
    (Fin (2 ^ m) → (Fin m → ℝ))
  | 0, _, _, _ => fun _ => Fin.elim0
  | m + 1, R, H, u =>
      combineVerts (vertDecomp m R (projH R H) (Fin.init u))
        (pickFloor R H (Fin.init u) (u (Fin.last m)))
        (pickCeil R H (Fin.init u) (u (Fin.last m)))

lemma mem_convexHull_vertDecomp : ∀ {m : ℕ} {R : ℝ} {H : Finset (AffFun m)}
    {u : Fin m → ℝ}, u ∈ openBox m R → u ∉ BadSet m R H →
    u ∈ convexHull ℝ (Set.range (vertDecomp m R H u))
  | 0, R, H, u, _, _ => by
    have hu : u = vertDecomp 0 R H u 0 := Subsingleton.elim _ _
    rw [hu]
    exact subset_convexHull ℝ _ ⟨0, rfl⟩
  | m + 1, R, H, u, hbox, hgood => by
    have hbox' : Fin.init u ∈ openBox m R := fun j => hbox j.castSucc
    have hgood' : Fin.init u ∉ BadSet m R (projH R H) := fun h => hgood (Set.mem_union_right _ h)
    have hih := mem_convexHull_vertDecomp hbox' hgood'
    set W := vertDecomp m R (projH R H) (Fin.init u)
    set φ_lo := pickFloor R H (Fin.init u) (u (Fin.last m))
    set φ_hi := pickCeil R H (Fin.init u) (u (Fin.last m))
    have hlo := (pickFloor_spec (H := H) (Fin.init u) (hbox (Fin.last m)).1).2.1
    have hhi := (pickCeil_spec (H := H) (Fin.init u) (hbox (Fin.last m)).2).2.1
    -- Express Fin.init u as convex combination of W
    rw [convexHull_eq] at hih
    rcases hih with ⟨ι, s, w, z, hw0, hw1, hz, hcomb⟩
    have hidx : ∀ a ∈ s, ∃ k : Fin (2 ^ m), W k = z a := fun a ha => hz a ha
    choose idx hidx_eq using hidx
    -- Build convex weights on Fin (2^(m+1)) using α ∈ (0, 1) with u_last = (1-α)*φ_lo(u') + α*φ_hi(u')
    set den := evalAff φ_hi (Fin.init u) - evalAff φ_lo (Fin.init u)
    have hden_pos : 0 < den := by simp only [den]; linarith
    set α := (u (Fin.last m) - evalAff φ_lo (Fin.init u)) / den
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hden_pos.le
    have hα1 : α ≤ 1 := (div_le_one hden_pos).mpr (by simp only [den]; linarith)
    let w_lo : Fin (2 ^ m) → ℝ := fun k => ∑ a ∈ s.attach, if idx a.1 a.2 = k then w a.1 else 0
    have hw_lo_nn : ∀ k, 0 ≤ w_lo k := fun k =>
      Finset.sum_nonneg fun a _ => by split_ifs; exact hw0 a.1 a.2; exact le_refl 0
    have hw_lo_sum : ∑ k : Fin (2 ^ m), w_lo k = 1 := by
      simp only [w_lo]; rw [Finset.sum_comm]
      calc ∑ a ∈ s.attach, ∑ k : Fin (2 ^ m), (if idx a.1 a.2 = k then w a.1 else 0)
          = ∑ a ∈ s.attach, w a.1 := Finset.sum_congr rfl fun a _ => by simp
        _ = ∑ a ∈ s, w a := Finset.sum_attach s w
        _ = 1 := hw1
    have hw_lo_comb : ∑ k : Fin (2 ^ m), w_lo k • W k = Fin.init u := by
      rw [← hcomb, Finset.centerMass_eq_of_sum_1 _ _ hw1]
      simp only [w_lo, Finset.sum_smul]
      rw [Finset.sum_comm]
      calc ∑ a ∈ s.attach, ∑ k : Fin (2 ^ m), (if idx a.1 a.2 = k then w a.1 else 0) • W k
          = ∑ a ∈ s.attach, w a.1 • z a.1 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single (idx a.1 a.2)]
            · simp [hidx_eq a.1 a.2]
            · intro k _ hne; simp [Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = ∑ a ∈ s, w a • z a := Finset.sum_attach s (fun a => w a • z a)
    -- Affine preservation of evalAff on convex combination
    have heval_comb : ∀ φ : AffFun m,
        ∑ k : Fin (2 ^ m), w_lo k * evalAff φ (W k) = evalAff φ (Fin.init u) := by
      intro φ
      simp only [evalAff, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_lo_sum, one_mul]
      congr 1
      rw [← hw_lo_comb]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    -- Define weights on Fin (2^(m+1))
    let wt : Fin (2 ^ (m + 1)) → ℝ := fun k =>
      if hk : k.1 < 2 ^ m then (1 - α) * w_lo ⟨k.1, hk⟩
      else α * w_lo ⟨k.1 - 2 ^ m, sub_pow_lt k hk⟩
    have hsplit_sum : ∀ {E : Type} [AddCommMonoid E] (F : Fin (2 ^ (m + 1)) → E),
        ∑ k : Fin (2 ^ (m + 1)), F k =
          (∑ k : Fin (2 ^ m), F ⟨k.1, lt_of_lt_of_le k.2 (by rw [pow_succ]; omega)⟩) +
          (∑ k : Fin (2 ^ m), F ⟨k.1 + 2 ^ m, by have hklt : k.1 < 2 ^ m := k.2; rw [pow_succ]; omega⟩) := by
      intro E _ F
      set S1 := (Finset.univ : Finset (Fin (2 ^ (m + 1)))).filter (fun k => k.1 < 2 ^ m)
      set S2 := (Finset.univ : Finset (Fin (2 ^ (m + 1)))).filter (fun k => ¬ k.1 < 2 ^ m)
      have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : S1 ∪ S2 = Finset.univ := by ext k; simp [S1, S2]; omega
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (2 ^ m)))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun k _ => ⟨⟨k.1, lt_of_lt_of_le k.2 (by rw [pow_succ]; omega)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
          (fun _ _ => rfl)
      · refine Finset.sum_bij (fun k hk =>
            (⟨k.1 - 2 ^ m, sub_pow_lt k (Finset.mem_filter.mp hk).2⟩ : Fin (2 ^ m)))
          (fun _ _ => Finset.mem_univ _)
          (fun k₁ hk₁ k₂ hk₂ h => by
            have h1 := (Finset.mem_filter.mp hk₁).2
            have h2 := (Finset.mem_filter.mp hk₂).2
            have hv : k₁.1 - 2 ^ m = k₂.1 - 2 ^ m := by simpa [Fin.ext_iff] using h
            exact Fin.ext (by omega))
          (fun k _ => ⟨⟨k.1 + 2 ^ m, by have hklt : k.1 < 2 ^ m := k.2; rw [pow_succ]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun k hk => by
            have h1 := (Finset.mem_filter.mp hk).2
            congr 1; exact Fin.ext (by dsimp; omega))
    have hwt_nn : ∀ k, 0 ≤ wt k := fun k => by
      unfold wt; split_ifs
      · exact mul_nonneg (by linarith) (hw_lo_nn _)
      · exact mul_nonneg hα0 (hw_lo_nn _)
    have hwt_sum : ∑ k : Fin (2 ^ (m + 1)), wt k = 1 := by
      rw [hsplit_sum wt]
      have hs1 : ∑ k : Fin (2 ^ m), wt ⟨k.1, lt_of_lt_of_le k.2 (by rw [pow_succ]; omega)⟩ =
          (1 - α) * ∑ k : Fin (2 ^ m), w_lo k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by simp [wt, k.2]
      have hs2 : ∑ k : Fin (2 ^ m), wt ⟨k.1 + 2 ^ m, by have := k.2; rw [pow_succ]; omega⟩ =
          α * ∑ k : Fin (2 ^ m), w_lo k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by
          have hnot : ¬ (k.1 + 2 ^ m < 2 ^ m) := by omega
          simp only [wt, dite_eq_right hnot]
          congr 2; exact Fin.ext (by dsimp; omega)
      rw [hs1, hs2, hw_lo_sum]; ring
    have hwt_comb : ∑ k : Fin (2 ^ (m + 1)), wt k • vertDecomp (m + 1) R H u k = u := by
      rw [hsplit_sum (fun k => wt k • vertDecomp (m + 1) R H u k)]
      ext j
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Fin.lastCases ?_ ?_ j
      · have hs1 : ∑ k : Fin (2 ^ m), wt ⟨k.1, lt_of_lt_of_le k.2 (by rw [pow_succ]; omega)⟩ *
            vertDecomp (m + 1) R H u ⟨k.1, lt_of_lt_of_le k.2 (by rw [pow_succ]; omega)⟩ (Fin.last m) =
            (1 - α) * evalAff φ_lo (Fin.init u) := by
          rw [← heval_comb φ_lo, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by
            simp only [wt, vertDecomp, combineVerts, dite_eq_left k.2, Fin.snoc_last]
            ring
        have hs2 : ∑ k : Fin (2 ^ m), wt ⟨k.1 + 2 ^ m, by have := k.2; rw [pow_succ]; omega⟩ *
            vertDecomp (m + 1) R H u ⟨k.1 + 2 ^ m, by have := k.2; rw [pow_succ]; omega⟩ (Fin.last m) =
            α * evalAff φ_hi (Fin.init u) := by
          rw [← heval_comb φ_hi, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by
            have hnot : ¬ (k.1 + 2 ^ m < 2 ^ m) := by omega
            simp only [wt, vertDecomp, combineVerts, dite_eq_right hnot, Fin.snoc_last]
            have hEq : (⟨k.1 + 2 ^ m - 2 ^ m, by have := k.2; omega⟩ : Fin (2 ^ m)) = k :=
              Fin.ext (by dsimp; omega)
            rw [hEq]; ring
        rw [hs1, hs2]
        have hden_ne : evalAff φ_hi (Fin.init u) - evalAff φ_lo (Fin.init u) ≠ 0 := hden_pos.ne'
        simp only [α, den]
        field_simp [hden_ne]
        ring
      · intro i
        have hs1 : ∑ k : Fin (2 ^ m), wt ⟨k.1, lt_of_lt_of_le k.2 (by rw [pow_succ]; omega)⟩ *
            vertDecomp (m + 1) R H u ⟨k.1, lt_of_lt_of_le k.2 (by rw [pow_succ]; omega)⟩ i.castSucc =
            (1 - α) * Fin.init u i := by
          have := congrFun hw_lo_comb i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
          rw [← this, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by
            simp only [wt, vertDecomp, combineVerts, dite_eq_left k.2, Fin.snoc_castSucc]
            ring
        have hs2 : ∑ k : Fin (2 ^ m), wt ⟨k.1 + 2 ^ m, by have := k.2; rw [pow_succ]; omega⟩ *
            vertDecomp (m + 1) R H u ⟨k.1 + 2 ^ m, by have := k.2; rw [pow_succ]; omega⟩ i.castSucc =
            α * Fin.init u i := by
          have := congrFun hw_lo_comb i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
          rw [← this, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by
            have hnot : ¬ (k.1 + 2 ^ m < 2 ^ m) := by omega
            simp only [wt, vertDecomp, combineVerts, dite_eq_right hnot, Fin.snoc_castSucc]
            have hEq : (⟨k.1 + 2 ^ m - 2 ^ m, by have := k.2; omega⟩ : Fin (2 ^ m)) = k :=
              Fin.ext (by dsimp; omega)
            rw [hEq]; ring
        rw [hs1, hs2]
        simp only [Fin.init_def]
        ring
    rw [convexHull_eq]
    refine ⟨Fin (2 ^ (m + 1)), Finset.univ, wt, vertDecomp (m + 1) R H u,
      fun k _ => hwt_nn k, hwt_sum, fun k _ => ⟨k, rfl⟩, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hwt_sum]
    exact hwt_comb

lemma vertDecomp_same_sign : ∀ {m : ℕ} {R : ℝ} {H : Finset (AffFun m)}
    {u : Fin m → ℝ}, u ∈ openBox m R → u ∉ BadSet m R H →
    ∀ h ∈ H,
      (0 < evalAff h u → ∀ k : Fin (2 ^ m), 0 ≤ evalAff h (vertDecomp m R H u k)) ∧
      (evalAff h u < 0 → ∀ k : Fin (2 ^ m), evalAff h (vertDecomp m R H u k) ≤ 0)
  | 0, R, H, u, _, _, h, _ => by
    have heq : ∀ k : Fin (2 ^ 0), vertDecomp 0 R H u k = u := fun k => Subsingleton.elim _ _
    exact ⟨fun hp k => (heq k).symm ▸ hp.le, fun hn k => (heq k).symm ▸ hn.le⟩
  | m + 1, R, H, u, hbox, hgood, h, hhH => by
    have hbox' : Fin.init u ∈ openBox m R := fun j => hbox j.castSucc
    have hgood' : Fin.init u ∉ BadSet m R (projH R H) := fun hb => hgood (Set.mem_union_right _ hb)
    set W := vertDecomp m R (projH R H) (Fin.init u)
    set φ_lo := pickFloor R H (Fin.init u) (u (Fin.last m))
    set φ_hi := pickCeil R H (Fin.init u) (u (Fin.last m))
    have hlo_spec := pickFloor_spec (H := H) (Fin.init u) (hbox (Fin.last m)).1
    have hhi_spec := pickCeil_spec (H := H) (Fin.init u) (hbox (Fin.last m)).2
    -- Order preservation of fSet on vertices W k
    have hord : ∀ φ₁ ∈ fSet R H, ∀ φ₂ ∈ fSet R H,
        evalAff φ₁ (Fin.init u) ≤ evalAff φ₂ (Fin.init u) →
        ∀ k : Fin (2 ^ m), evalAff φ₁ (W k) ≤ evalAff φ₂ (W k) := by
      intro φ₁ h1 φ₂ h2 hle k
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [fSet_distinct_on_good hgood h1 h2 heq]
      · by_cases hlin : φ₂.1 = φ₁.1
        · simp only [evalAff, hlin] at hlt ⊢; linarith
        · have hd_in : (φ₂.1 - φ₁.1, φ₂.2 - φ₁.2) ∈ projH R H := by
            unfold projH; rw [Finset.mem_filter]
            exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(φ₂, φ₁), Finset.mem_product.mpr ⟨h2, h1⟩, rfl⟩), sub_ne_zero.mpr hlin⟩
          have hd_pos : 0 < evalAff (φ₂.1 - φ₁.1, φ₂.2 - φ₁.2) (Fin.init u) := by
            simp only [evalAff, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
            unfold evalAff at hlt; linarith
          have hd_nn := (vertDecomp_same_sign hbox' hgood' _ hd_in).1 hd_pos k
          simp only [evalAff, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at hd_nn
          unfold evalAff; linarith
    by_cases hlast : h.1 (Fin.last m) = 0
    · -- Vertical hyperplane (or constant)
      have heval_v : ∀ v : Fin (m + 1) → ℝ, evalAff h v = evalAff (Fin.init h.1, h.2) (Fin.init v) := by
        intro v; unfold evalAff; rw [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero]; rfl
      by_cases hlin0 : Fin.init h.1 = 0
      · have hconst : ∀ v, evalAff h v = h.2 := fun v => by rw [heval_v v]; simp [evalAff, hlin0]
        exact ⟨fun hp k => by rw [hconst, ← hconst u]; exact hp.le,
               fun hn k => by rw [hconst, ← hconst u]; exact hn.le⟩
      · have hv_in : (Fin.init h.1, h.2) ∈ projH R H := by
          unfold projH; rw [Finset.mem_filter]
          exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨h, Finset.mem_filter.mpr ⟨hhH, hlast⟩, rfl⟩), hlin0⟩
        have hih := vertDecomp_same_sign hbox' hgood' _ hv_in
        have hinit_k : ∀ k : Fin (2 ^ (m + 1)),
            ∃ k' : Fin (2 ^ m), Fin.init (vertDecomp (m + 1) R H u k) = W k' := by
          intro k; unfold vertDecomp combineVerts
          split_ifs with hk
          · exact ⟨⟨k.1, hk⟩, by simp [W]⟩
          · exact ⟨⟨k.1 - 2 ^ m, sub_pow_lt k hk⟩, by simp [W]⟩
        refine ⟨fun hp k => ?_, fun hn k => ?_⟩
        · rcases hinit_k k with ⟨k', hk'⟩
          rw [heval_v, hk']; exact hih.1 (heval_v u ▸ hp) k'
        · rcases hinit_k k with ⟨k', hk'⟩
          rw [heval_v, hk']; exact hih.2 (heval_v u ▸ hn) k'
    · -- Non-vertical hyperplane: evalAff h v = a_m * (v_m - evalAff (solveLast h) (init v))
      have hφ_in : solveLast h ∈ fSet R H :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hhH, hlast⟩, rfl⟩)
      have hne0 : evalAff h u ≠ 0 := by
        intro h0
        apply hgood
        refine Set.mem_union_left _ ?_
        have hlin_ne : h.1 ≠ 0 := fun h1 => hlast (congrFun h1 (Fin.last m))
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hhH, hlin_ne⟩) h0
      have hdiff_ne : u (Fin.last m) ≠ evalAff (solveLast h) (Fin.init u) := by
        intro heq; apply hne0
        rw [evalAff_eq_mul_sub_solveLast h hlast u, heq, sub_self, mul_zero]
      have hvert_eval : ∀ k : Fin (2 ^ (m + 1)),
          ∃ k' : Fin (2 ^ m),
            evalAff h (vertDecomp (m + 1) R H u k) =
              h.1 (Fin.last m) * (evalAff φ_lo (W k') - evalAff (solveLast h) (W k')) ∨
            evalAff h (vertDecomp (m + 1) R H u k) =
              h.1 (Fin.last m) * (evalAff φ_hi (W k') - evalAff (solveLast h) (W k')) := by
        intro k
        rw [evalAff_eq_mul_sub_solveLast h hlast]
        unfold vertDecomp combineVerts
        split_ifs with hk
        · exact ⟨⟨k.1, hk⟩, Or.inl (by simp [W, φ_lo])⟩
        · exact ⟨⟨k.1 - 2 ^ m, sub_pow_lt k hk⟩, Or.inr (by simp [W, φ_hi])⟩
      rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
      · -- u_last < solveLast h (u'), so φ_lo(u') < φ_hi(u') ≤ solveLast h (u')
        have hhi_le : evalAff φ_hi (Fin.init u) ≤ evalAff (solveLast h) (Fin.init u) :=
          hhi_spec.2.2 _ hφ_in hlt
        have hlo_le : evalAff φ_lo (Fin.init u) ≤ evalAff (solveLast h) (Fin.init u) := by
          linarith [hlo_spec.2.1, hhi_spec.2.1]
        have hsub_u : u (Fin.last m) - evalAff (solveLast h) (Fin.init u) < 0 := sub_neg.mpr hlt
        refine ⟨fun hp k => ?_, fun hn k => ?_⟩
        · have ham_neg : h.1 (Fin.last m) < 0 := by
            rw [evalAff_eq_mul_sub_solveLast h hlast u] at hp; nlinarith
          rcases hvert_eval k with ⟨k', hk' | hk'⟩ <;> rw [hk']
          · have := hord _ hlo_spec.1 _ hφ_in hlo_le k'; nlinarith
          · have := hord _ hhi_spec.1 _ hφ_in hhi_le k'; nlinarith
        · have ham_pos : 0 < h.1 (Fin.last m) := by
            rw [evalAff_eq_mul_sub_solveLast h hlast u] at hn; nlinarith
          rcases hvert_eval k with ⟨k', hk' | hk'⟩ <;> rw [hk']
          · have := hord _ hlo_spec.1 _ hφ_in hlo_le k'; nlinarith
          · have := hord _ hhi_spec.1 _ hφ_in hhi_le k'; nlinarith
      · -- solveLast h (u') < u_last, so solveLast h (u') ≤ φ_lo(u') < φ_hi(u')
        have hlo_ge : evalAff (solveLast h) (Fin.init u) ≤ evalAff φ_lo (Fin.init u) :=
          hlo_spec.2.2 _ hφ_in hgt
        have hhi_ge : evalAff (solveLast h) (Fin.init u) ≤ evalAff φ_hi (Fin.init u) := by
          linarith [hlo_spec.2.1, hhi_spec.2.1]
        have hsub_u : 0 < u (Fin.last m) - evalAff (solveLast h) (Fin.init u) := sub_pos.mpr hgt
        refine ⟨fun hp k => ?_, fun hn k => ?_⟩
        · have ham_pos : 0 < h.1 (Fin.last m) := by
            rw [evalAff_eq_mul_sub_solveLast h hlast u] at hp; nlinarith
          rcases hvert_eval k with ⟨k', hk' | hk'⟩ <;> rw [hk']
          · have := hord _ hφ_in _ hlo_spec.1 hlo_ge k'; nlinarith
          · have := hord _ hφ_in _ hhi_spec.1 hhi_ge k'; nlinarith
        · have ham_neg : h.1 (Fin.last m) < 0 := by
            rw [evalAff_eq_mul_sub_solveLast h hlast u] at hn; nlinarith
          rcases hvert_eval k with ⟨k', hk' | hk'⟩ <;> rw [hk']
          · have := hord _ hφ_in _ hlo_spec.1 hlo_ge k'; nlinarith
          · have := hord _ hφ_in _ hhi_spec.1 hhi_ge k'; nlinarith

lemma not_splits_of_mem {m : ℕ} {R : ℝ} {H : Finset (AffFun m)}
    {u : Fin m → ℝ} (hbox : u ∈ openBox m R) (hgood : u ∉ BadSet m R H)
    {h : AffFun m} (hhH : h ∈ H) :
    ¬ Splits h (vertDecomp m R H u) := by
  rintro ⟨⟨k₁, h1⟩, ⟨k₂, h2⟩⟩
  rcases lt_trichotomy (evalAff h u) 0 with hneg | hzero | hpos
  · linarith [(vertDecomp_same_sign hbox hgood h hhH).2 hneg k₂]
  · by_cases hlin : h.1 = 0
    · simp only [evalAff, hlin, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hzero h1
      linarith
    · cases m with
      | zero => exact hlin (Subsingleton.elim _ _)
      | succ m' =>
        apply hgood
        exact Set.mem_union_left _ (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hhH, hlin⟩) hzero)
  · linarith [(vertDecomp_same_sign hbox hgood h hhH).1 hpos k₁]

def defBound : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 + 2 * defBound m

lemma vertDecomp_defining_set : ∀ {m : ℕ} {R : ℝ} {H : Finset (AffFun m)}
    {u : Fin m → ℝ}, u ∈ openBox m R → u ∉ BadSet m R H →
    ∃ B : Finset (AffFun m), B ⊆ H ∧ B.card ≤ defBound m ∧
      ∀ H' : Finset (AffFun m), B ⊆ H' → H' ⊆ H →
        vertDecomp m R H' u = vertDecomp m R H u
  | 0, _, _, _, _, _ => ⟨∅, Finset.empty_subset _, by simp [defBound], fun _ _ _ => rfl⟩
  | m + 1, R, H, u, hbox, hgood => by
    have hbox' : Fin.init u ∈ openBox m R := fun j => hbox j.castSucc
    have hgood' : Fin.init u ∉ BadSet m R (projH R H) := fun hb => hgood (Set.mem_union_right _ hb)
    obtain ⟨B', hB'sub, hB'card, hB'eq⟩ := vertDecomp_defining_set hbox' hgood'
    -- Witness at most 1 element of H for any φ ∈ fSet R H
    have hφ_wit : ∀ φ ∈ fSet R H, ∃ Wφ : Finset (AffFun (m + 1)),
        Wφ ⊆ H ∧ Wφ.card ≤ 1 ∧ ∀ H', Wφ ⊆ H' → φ ∈ fSet R H' := by
      intro φ hφ
      rcases Finset.mem_union.mp hφ with hconst | himg
      · exact ⟨∅, Finset.empty_subset _, by simp, fun H' _ => Finset.mem_union_left _ hconst⟩
      · rcases Finset.mem_image.mp himg with ⟨h, hh, rfl⟩
        exact ⟨{h}, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hh).1, by simp,
          fun H' hsub => Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨h, Finset.mem_filter.mpr ⟨Finset.singleton_subset_iff.mp hsub, (Finset.mem_filter.mp hh).2⟩, rfl⟩)⟩
    -- Witness at most 2 elements of H for any g ∈ projH R H
    have hg_wit : ∀ g ∈ projH R H, ∃ Wg : Finset (AffFun (m + 1)),
        Wg ⊆ H ∧ Wg.card ≤ 2 ∧ ∀ H', Wg ⊆ H' → g ∈ projH R H' := by
      intro g hg
      have hg_ne : g.1 ≠ 0 := (Finset.mem_filter.mp hg).2
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hg).1 with hv | heq
      · rcases Finset.mem_image.mp hv with ⟨h, hh, rfl⟩
        refine ⟨{h}, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hh).1, by simp, fun H' hsub => ?_⟩
        unfold projH; rw [Finset.mem_filter]
        exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨h, Finset.mem_filter.mpr ⟨Finset.singleton_subset_iff.mp hsub, (Finset.mem_filter.mp hh).2⟩, rfl⟩), hg_ne⟩
      · rcases Finset.mem_image.mp heq with ⟨⟨φ₁, φ₂⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        obtain ⟨W1, hW1sub, hW1card, hW1in⟩ := hφ_wit φ₁ h1
        obtain ⟨W2, hW2sub, hW2card, hW2in⟩ := hφ_wit φ₂ h2
        refine ⟨W1 ∪ W2, Finset.union_subset hW1sub hW2sub, (Finset.card_union_le _ _).trans (by omega),
          fun H' hsub => ?_⟩
        unfold projH; rw [Finset.mem_filter]
        exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(φ₁, φ₂), Finset.mem_product.mpr
          ⟨hW1in H' (Finset.subset_union_left.trans hsub),
           hW2in H' (Finset.subset_union_right.trans hsub)⟩, rfl⟩), hg_ne⟩
    choose witG hwitG_sub hwitG_card hwitG_in using hg_wit
    set φ_lo := pickFloor R H (Fin.init u) (u (Fin.last m))
    set φ_hi := pickCeil R H (Fin.init u) (u (Fin.last m))
    have hlo_spec := pickFloor_spec (H := H) (Fin.init u) (hbox (Fin.last m)).1
    have hhi_spec := pickCeil_spec (H := H) (Fin.init u) (hbox (Fin.last m)).2
    obtain ⟨Wlo, hWlo_sub, hWlo_card, hWlo_in⟩ := hφ_wit φ_lo hlo_spec.1
    obtain ⟨Whi, hWhi_sub, hWhi_card, hWhi_in⟩ := hφ_wit φ_hi hhi_spec.1
    let B : Finset (AffFun (m + 1)) :=
      Wlo ∪ Whi ∪ B'.attach.biUnion (fun g => witG g.1 (hB'sub g.2))
    refine ⟨B, ?_, ?_, ?_⟩
    · refine Finset.union_subset (Finset.union_subset hWlo_sub hWhi_sub) ?_
      rw [Finset.biUnion_subset]
      intro g _; exact hwitG_sub g.1 (hB'sub g.2)
    · calc B.card ≤ (Wlo ∪ Whi).card + (B'.attach.biUnion (fun g => witG g.1 (hB'sub g.2))).card :=
            Finset.card_union_le _ _
        _ ≤ (Wlo.card + Whi.card) + ∑ g ∈ B'.attach, (witG g.1 (hB'sub g.2)).card :=
            Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
        _ ≤ (1 + 1) + ∑ _g ∈ B'.attach, 2 :=
            Nat.add_le_add (by omega) (Finset.sum_le_sum fun g _ => hwitG_card g.1 (hB'sub g.2))
        _ = 2 + B'.card * 2 := by simp
        _ ≤ defBound (m + 1) := by simp [defBound]; omega
    · intro H' hBH' hH'H
      have hB'_sub_proj : B' ⊆ projH R H' := by
        intro g hg
        refine hwitG_in g (hB'sub hg) H' ?_
        have h1 : witG g (hB'sub hg) ⊆ B'.attach.biUnion (fun x => witG x.1 (hB'sub x.2)) :=
          Finset.subset_biUnion_of_mem (fun x : B' => witG x.1 (hB'sub x.2)) (Finset.mem_attach B' ⟨g, hg⟩)
        exact (h1.trans Finset.subset_union_right).trans hBH'
      have hW_eq : vertDecomp m R (projH R H') (Fin.init u) =
          vertDecomp m R (projH R H) (Fin.init u) :=
        hB'eq (projH R H') hB'_sub_proj (projH_mono R hH'H)
      have hlo_eq : pickFloor R H' (Fin.init u) (u (Fin.last m)) = φ_lo := by
        have hlo' := pickFloor_spec (H := H') (Fin.init u) (hbox (Fin.last m)).1
        have hlo_in' : φ_lo ∈ fSet R H' :=
          hWlo_in H' ((Finset.subset_union_left.trans Finset.subset_union_left).trans hBH')
        have hle1 := hlo'.2.2 φ_lo hlo_in' hlo_spec.2.1
        have hle2 := hlo_spec.2.2 _ (fSet_mono R hH'H hlo'.1) hlo'.2.1
        exact fSet_distinct_on_good hgood (fSet_mono R hH'H hlo'.1) hlo_spec.1 (le_antisymm hle2 hle1)
      have hhi_eq : pickCeil R H' (Fin.init u) (u (Fin.last m)) = φ_hi := by
        have hhi' := pickCeil_spec (H := H') (Fin.init u) (hbox (Fin.last m)).2
        have hhi_in' : φ_hi ∈ fSet R H' :=
          hWhi_in H' ((Finset.subset_union_right.trans Finset.subset_union_left).trans hBH')
        have hle1 := hhi'.2.2 φ_hi hhi_in' hhi_spec.2.1
        have hle2 := hhi_spec.2.2 _ (fSet_mono R hH'H hhi'.1) hhi'.2.1
        exact fSet_distinct_on_good hgood (fSet_mono R hH'H hhi'.1) hhi_spec.1 (le_antisymm hle1 hle2)
      unfold vertDecomp
      rw [hW_eq, hlo_eq, hhi_eq]

def rangeBound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, r => rangeBound m (r + (r + 2) ^ 2) * (r + 2) ^ 2

lemma rangeBound_mono : ∀ (m : ℕ) {r₁ r₂ : ℕ}, r₁ ≤ r₂ → rangeBound m r₁ ≤ rangeBound m r₂
  | 0, _, _, _ => le_refl 1
  | m + 1, r₁, r₂, h => by
    unfold rangeBound
    have h1 : r₁ + (r₁ + 2) ^ 2 ≤ r₂ + (r₂ + 2) ^ 2 := by nlinarith
    have h2 : (r₁ + 2) ^ 2 ≤ (r₂ + 2) ^ 2 := by nlinarith
    exact Nat.mul_le_mul (rangeBound_mono m h1) h2

lemma rangeBound_pos : ∀ (m r : ℕ), 0 < rangeBound m r
  | 0, _ => by simp [rangeBound]
  | m + 1, r => by
    unfold rangeBound
    exact Nat.mul_pos (rangeBound_pos m _) (by positivity)

noncomputable def possibleV : ∀ (m : ℕ), ℝ → Finset (AffFun m) →
    Finset (Fin (2 ^ m) → (Fin m → ℝ))
  | 0, _, _ => {fun _ => Fin.elim0}
  | m + 1, R, H =>
      ((possibleV m R (projH R H)) ×ˢ (fSet R H ×ˢ fSet R H)).image
        (fun t => combineVerts t.1 t.2.1 t.2.2)

lemma vertDecomp_mem_possibleV : ∀ {m : ℕ} {R : ℝ} {H : Finset (AffFun m)}
    {u : Fin m → ℝ}, u ∈ openBox m R → u ∉ BadSet m R H →
    vertDecomp m R H u ∈ possibleV m R H
  | 0, _, _, _, _, _ => by simp [vertDecomp, possibleV]
  | m + 1, R, H, u, hbox, hgood => by
    have hbox' : Fin.init u ∈ openBox m R := fun j => hbox j.castSucc
    have hgood' : Fin.init u ∉ BadSet m R (projH R H) := fun hb => hgood (Set.mem_union_right _ hb)
    have hih := vertDecomp_mem_possibleV hbox' hgood'
    have hlo := (pickFloor_spec (H := H) (Fin.init u) (hbox (Fin.last m)).1).1
    have hhi := (pickCeil_spec (H := H) (Fin.init u) (hbox (Fin.last m)).2).1
    exact Finset.mem_image.mpr ⟨(_, (_, _)),
      Finset.mem_product.mpr ⟨hih, Finset.mem_product.mpr ⟨hlo, hhi⟩⟩, rfl⟩

lemma possibleV_card_le : ∀ (m : ℕ) (R : ℝ) (H : Finset (AffFun m)),
    (possibleV m R H).card ≤ rangeBound m H.card
  | 0, _, _ => by simp [possibleV, rangeBound]
  | m + 1, R, H => by
    unfold possibleV rangeBound
    calc _ ≤ (possibleV m R (projH R H) ×ˢ (fSet R H ×ˢ fSet R H)).card := Finset.card_image_le
      _ = (possibleV m R (projH R H)).card * ((fSet R H).card * (fSet R H).card) := by
          rw [Finset.card_product, Finset.card_product]
      _ ≤ rangeBound m (projH R H).card * ((H.card + 2) * (H.card + 2)) :=
          Nat.mul_le_mul (possibleV_card_le m R (projH R H))
            (Nat.mul_le_mul (fSet_card_le R H) (fSet_card_le R H))
      _ ≤ rangeBound m (H.card + (H.card + 2) ^ 2) * (H.card + 2) ^ 2 := by
          rw [← sq (H.card + 2)]
          exact Nat.mul_le_mul_right _ (rangeBound_mono m (projH_card_le R H))

/-! Part 2: Measurable Tuple Mirror and Clarkson Sampling Lemma -/

noncomputable def fTup {m r : ℕ} (R : ℝ) (hs : Fin r → AffFun (m + 1)) :
    Fin (r + 2) → AffFun m :=
  fun i =>
    if h1 : i.1 < r then
      let h := hs ⟨i.1, h1⟩
      if h.1 (Fin.last m) ≠ 0 then solveLast h else constAff m (-R)
    else if i.1 = r then constAff m (-R)
    else constAff m R

lemma measurable_fTup {m r : ℕ} (R : ℝ) : Measurable (fTup (m := m) (r := r) R) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold fTup
  split_ifs with h1 _
  · have hm_h : Measurable (fun hs : Fin r → AffFun (m + 1) => hs ⟨i.1, h1⟩) :=
      measurable_pi_apply _
    have hcond : MeasurableSet {hs : Fin r → AffFun (m + 1) | (hs ⟨i.1, h1⟩).1 (Fin.last m) ≠ 0} :=
      (isClosed_eq ((continuous_apply (Fin.last m)).comp (continuous_fst.comp (continuous_apply _)))
        continuous_const).measurableSet.compl
    have hsolve : Measurable (fun hs : Fin r → AffFun (m + 1) => solveLast (hs ⟨i.1, h1⟩)) := by
      unfold solveLast
      refine Measurable.prodMk ?_ ?_
      · refine measurable_pi_iff.mpr fun j => ?_
        have hnum : Measurable (fun hs : Fin r → AffFun (m + 1) => -(hs ⟨i.1, h1⟩).1 j.castSucc) :=
          ((measurable_pi_apply j.castSucc).comp (measurable_fst.comp hm_h)).neg
        have hden : Measurable (fun hs : Fin r → AffFun (m + 1) => (hs ⟨i.1, h1⟩).1 (Fin.last m)) :=
          (measurable_pi_apply (Fin.last m)).comp (measurable_fst.comp hm_h)
        exact hnum.div hden
      · have hnum : Measurable (fun hs : Fin r → AffFun (m + 1) => -(hs ⟨i.1, h1⟩).2) :=
          (measurable_snd.comp hm_h).neg
        have hden : Measurable (fun hs : Fin r → AffFun (m + 1) => (hs ⟨i.1, h1⟩).1 (Fin.last m)) :=
          (measurable_pi_apply (Fin.last m)).comp (measurable_fst.comp hm_h)
        exact hnum.div hden
    exact Measurable.ite hcond hsolve measurable_const
  · exact measurable_const
  · exact measurable_const

lemma image_fTup_eq_fSet {m r : ℕ} (R : ℝ) (hs : Fin r → AffFun (m + 1)) :
    Finset.univ.image (fTup R hs) = fSet R (Finset.univ.image hs) := by
  ext φ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, fSet, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
  constructor
  · rintro ⟨i, rfl⟩
    unfold fTup
    by_cases h1 : i.1 < r
    · simp only [dite_eq_left h1]
      by_cases hne : (hs ⟨i.1, h1⟩).1 (Fin.last m) ≠ 0
      · simp only [ite_eq_left hne]
        exact Or.inr ⟨hs ⟨i.1, h1⟩, ⟨⟨⟨i.1, h1⟩, rfl⟩, hne⟩, rfl⟩
      · simp [hne]
    · simp only [dite_eq_right h1]
      by_cases h2 : i.1 = r
      · simp [h2]
      · simp [h2]
  · rintro ((rfl | rfl) | ⟨h, ⟨⟨j, rfl⟩, hne⟩, rfl⟩)
    · refine ⟨⟨r, by omega⟩, ?_⟩
      simp [fTup]
    · refine ⟨⟨r + 1, by omega⟩, ?_⟩
      simp [fTup]
    · refine ⟨⟨j.1, by omega⟩, ?_⟩
      simp [fTup, j.2, hne]

noncomputable def projTup {m r : ℕ} (R : ℝ) (hs : Fin r → AffFun (m + 1)) :
    Fin (r + (r + 2) * (r + 2)) → AffFun m :=
  fun i =>
    if h1 : i.1 < r then
      let h := hs ⟨i.1, h1⟩
      if h.1 (Fin.last m) = 0 then (Fin.init h.1, h.2) else constAff m 0
    else
      let p := finProdFinEquiv.symm ⟨i.1 - r, by have := i.2; omega⟩
      let φ₁ := fTup R hs p.1
      let φ₂ := fTup R hs p.2
      (φ₁.1 - φ₂.1, φ₁.2 - φ₂.2)

lemma measurable_projTup {m r : ℕ} (R : ℝ) : Measurable (projTup (m := m) (r := r) R) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold projTup
  split_ifs with h1
  · have hm_h : Measurable (fun hs : Fin r → AffFun (m + 1) => hs ⟨i.1, h1⟩) :=
      measurable_pi_apply _
    have hcond : MeasurableSet {hs : Fin r → AffFun (m + 1) | (hs ⟨i.1, h1⟩).1 (Fin.last m) = 0} :=
      (isClosed_eq ((continuous_apply (Fin.last m)).comp (continuous_fst.comp (continuous_apply _)))
        continuous_const).measurableSet
    have hvis : Measurable (fun hs : Fin r → AffFun (m + 1) =>
        (Fin.init (hs ⟨i.1, h1⟩).1, (hs ⟨i.1, h1⟩).2)) := by
      refine Measurable.prodMk ?_ (measurable_snd.comp hm_h)
      exact measurable_pi_iff.mpr fun j => (measurable_pi_apply j.castSucc).comp (measurable_fst.comp hm_h)
    exact Measurable.ite hcond hvis measurable_const
  · set p := finProdFinEquiv.symm (⟨i.1 - r, by have := i.2; omega⟩ : Fin ((r + 2) * (r + 2)))
    have hf1 : Measurable (fun hs : Fin r → AffFun (m + 1) => fTup R hs p.1) :=
      (measurable_pi_apply p.1).comp (measurable_fTup R)
    have hf2 : Measurable (fun hs : Fin r → AffFun (m + 1) => fTup R hs p.2) :=
      (measurable_pi_apply p.2).comp (measurable_fTup R)
    exact Measurable.prodMk ((measurable_fst.comp hf1).sub (measurable_fst.comp hf2))
      ((measurable_snd.comp hf1).sub (measurable_snd.comp hf2))

lemma projH_eq_filter_projTup {m r : ℕ} (R : ℝ) (hs : Fin r → AffFun (m + 1)) :
    projH R (Finset.univ.image hs) = (Finset.univ.image (projTup R hs)).filter (fun g => g.1 ≠ 0) := by
  ext g
  simp only [projH, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and]
  rw [← image_fTup_eq_fSet]
  constructor
  · rintro ⟨⟨h, ⟨⟨j, rfl⟩, hlast⟩, rfl⟩ | ⟨⟨φ₁, φ₂⟩, ⟨h1, h2⟩, rfl⟩, hgne⟩
    · refine ⟨⟨⟨j.1, by omega⟩, ?_⟩, hgne⟩
      simp [projTup, j.2, hlast]
    · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
      set idx := finProdFinEquiv (a, b)
      refine ⟨⟨⟨r + idx.1, by omega⟩, ?_⟩, hgne⟩
      have hnot : ¬ (r + idx.1 < r) := by omega
      simp only [projTup, dite_eq_right hnot]
      have hEq : (⟨r + idx.1 - r, by omega⟩ : Fin ((r + 2) * (r + 2))) = idx := Fin.ext (by dsimp; omega)
      rw [hEq, Equiv.symm_apply_apply]
  · rintro ⟨⟨i, rfl⟩, hgne⟩
    refine ⟨?_, hgne⟩
    unfold projTup
    by_cases h1 : i.1 < r
    · simp only [dite_eq_left h1]
      by_cases hlast : (hs ⟨i.1, h1⟩).1 (Fin.last m) = 0
      · simp only [ite_eq_left hlast]
        exact Or.inl ⟨hs ⟨i.1, h1⟩, ⟨⟨⟨i.1, h1⟩, rfl⟩, hlast⟩, rfl⟩
      · exfalso
        simp only [projTup, dite_eq_left h1, ite_eq_right hlast, constAff] at hgne
        exact hgne rfl
    · simp only [dite_eq_right h1]
      set p := finProdFinEquiv.symm (⟨i.1 - r, by have := i.2; omega⟩ : Fin ((r + 2) * (r + 2)))
      exact Or.inr ⟨(fTup R hs p.1, fTup R hs p.2),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, rfl⟩

-- Notice BadSet and vertDecomp ONLY depend on H.filter (·.1 ≠ 0)!!
-- Wait: let's prove vertDecomp_eq_of_filter_nonConst for projTup!
lemma fSet_filter_nonConst {m : ℕ} (R : ℝ) (H : Finset (AffFun (m + 1))) :
    fSet R (H.filter (fun h => h.1 ≠ 0)) = fSet R H := by
  ext φ
  simp only [fSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (h | ⟨a, ⟨⟨haH, _⟩, hal⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ⟨haH, hal⟩, rfl⟩
  · rintro (h | ⟨a, ⟨haH, hal⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ⟨⟨haH, fun h0 => hal (congrFun h0 (Fin.last m))⟩, hal⟩, rfl⟩

lemma projH_filter_nonConst {m : ℕ} (R : ℝ) (H : Finset (AffFun (m + 1))) :
    projH R (H.filter (fun h => h.1 ≠ 0)) = projH R H := by
  ext g
  simp only [projH, fSet_filter_nonConst, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ⟨⟨haH, _⟩, hal⟩, rfl⟩ | h2, hgne⟩
    · exact ⟨Or.inl ⟨a, ⟨haH, hal⟩, rfl⟩, hgne⟩
    · exact ⟨Or.inr h2, hgne⟩
  · rintro ⟨⟨a, ⟨haH, hal⟩, rfl⟩ | h2, hgne⟩
    · refine ⟨Or.inl ⟨a, ⟨⟨haH, fun h0 => hgne (by ext j; exact congrFun h0 j.castSucc)⟩, hal⟩, rfl⟩, hgne⟩
    · exact ⟨Or.inr h2, hgne⟩

lemma BadSet_filter_nonConst : ∀ {m : ℕ} (R : ℝ) (H : Finset (AffFun m)),
    BadSet m R (H.filter (fun h => h.1 ≠ 0)) = BadSet m R H
  | 0, _, _ => rfl
  | m + 1, R, H => by
    unfold BadSet
    rw [Finset.filter_filter, projH_filter_nonConst]
    simp

lemma vertDecomp_filter_nonConst : ∀ {m : ℕ} (R : ℝ) (H : Finset (AffFun m)) (u : Fin m → ℝ),
    vertDecomp m R (H.filter (fun h => h.1 ≠ 0)) u = vertDecomp m R H u
  | 0, _, _, _ => rfl
  | m + 1, R, H, u => by
    have hlo : pickFloor R (H.filter (fun h => h.1 ≠ 0)) (Fin.init u) (u (Fin.last m)) =
        pickFloor R H (Fin.init u) (u (Fin.last m)) := by
      unfold pickFloor; simp only [fSet_filter_nonConst]
    have hhi : pickCeil R (H.filter (fun h => h.1 ≠ 0)) (Fin.init u) (u (Fin.last m)) =
        pickCeil R H (Fin.init u) (u (Fin.last m)) := by
      unfold pickCeil; simp only [fSet_filter_nonConst]
    unfold vertDecomp
    rw [projH_filter_nonConst, hlo, hhi]

-- Deterministic measurable floor/ceiling picker on a finite tuple Fin k → AffFun m
noncomputable def pickMaxBelow {m : ℕ} (dflt : AffFun m) :
    ∀ {k : ℕ}, (Fin k → AffFun m) → (Fin m → ℝ) → ℝ → AffFun m
  | 0, _, _, _ => dflt
  | k + 1, fs, u', t =>
      let prev := pickMaxBelow dflt (fun j : Fin k => fs j.castSucc) u' t
      let cur := fs (Fin.last k)
      if evalAff cur u' < t ∧ (evalAff prev u' < evalAff cur u' ∨ ¬ (evalAff prev u' < t)) then cur
      else prev

noncomputable def pickMinAbove {m : ℕ} (dflt : AffFun m) :
    ∀ {k : ℕ}, (Fin k → AffFun m) → (Fin m → ℝ) → ℝ → AffFun m
  | 0, _, _, _ => dflt
  | k + 1, fs, u', t =>
      let prev := pickMinAbove dflt (fun j : Fin k => fs j.castSucc) u' t
      let cur := fs (Fin.last k)
      if t < evalAff cur u' ∧ (evalAff cur u' < evalAff prev u' ∨ ¬ (t < evalAff prev u')) then cur
      else prev

lemma measurable_pickMaxBelow {m : ℕ} (dflt : AffFun m) :
    ∀ {k : ℕ}, Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin k → AffFun m) =>
      pickMaxBelow dflt p.2 p.1.1 p.1.2)
  | 0 => measurable_const
  | k + 1 => by
    have hprev : Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin (k + 1) → AffFun m) =>
        pickMaxBelow dflt (fun j : Fin k => p.2 j.castSucc) p.1.1 p.1.2) :=
      (measurable_pickMaxBelow dflt (k := k)).comp
        (Measurable.prodMk measurable_fst
          (measurable_pi_iff.mpr fun j => (measurable_pi_apply j.castSucc).comp measurable_snd))
    have hcur : Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin (k + 1) → AffFun m) =>
        p.2 (Fin.last k)) := (measurable_pi_apply (Fin.last k)).comp measurable_snd
    have hu' : Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin (k + 1) → AffFun m) => p.1.1) :=
      measurable_fst.comp measurable_fst
    have ht : Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin (k + 1) → AffFun m) => p.1.2) :=
      measurable_snd.comp measurable_fst
    have he_cur : Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin (k + 1) → AffFun m) =>
        evalAff (p.2 (Fin.last k)) p.1.1) := measurable_evalAff.comp (hcur.prodMk hu')
    have he_prev : Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin (k + 1) → AffFun m) =>
        evalAff (pickMaxBelow dflt (fun j : Fin k => p.2 j.castSucc) p.1.1 p.1.2) p.1.1) :=
      measurable_evalAff.comp (hprev.prodMk hu')
    have hcond : MeasurableSet {p : ((Fin m → ℝ) × ℝ) × (Fin (k + 1) → AffFun m) |
        evalAff (p.2 (Fin.last k)) p.1.1 < p.1.2 ∧
        (evalAff (pickMaxBelow dflt (fun j : Fin k => p.2 j.castSucc) p.1.1 p.1.2) p.1.1 <
          evalAff (p.2 (Fin.last k)) p.1.1 ∨
         ¬ (evalAff (pickMaxBelow dflt (fun j : Fin k => p.2 j.castSucc) p.1.1 p.1.2) p.1.1 < p.1.2))} :=
      (measurableSet_lt he_cur ht).inter
        ((measurableSet_lt he_prev he_cur).union (measurableSet_lt he_prev ht).compl)
    exact Measurable.ite hcond hcur hprev

lemma measurable_pickMinAbove {m : ℕ} (dflt : AffFun m) :
    ∀ {k : ℕ}, Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin k → AffFun m) =>
      pickMinAbove dflt p.2 p.1.1 p.1.2)
  | 0 => measurable_const
  | k + 1 => by
    have hprev : Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin (k + 1) → AffFun m) =>
        pickMinAbove dflt (fun j : Fin k => p.2 j.castSucc) p.1.1 p.1.2) :=
      (measurable_pickMinAbove dflt (k := k)).comp
        (Measurable.prodMk measurable_fst
          (measurable_pi_iff.mpr fun j => (measurable_pi_apply j.castSucc).comp measurable_snd))
    have hcur : Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin (k + 1) → AffFun m) =>
        p.2 (Fin.last k)) := (measurable_pi_apply (Fin.last k)).comp measurable_snd
    have hu' : Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin (k + 1) → AffFun m) => p.1.1) :=
      measurable_fst.comp measurable_fst
    have ht : Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin (k + 1) → AffFun m) => p.1.2) :=
      measurable_snd.comp measurable_fst
    have he_cur : Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin (k + 1) → AffFun m) =>
        evalAff (p.2 (Fin.last k)) p.1.1) := measurable_evalAff.comp (hcur.prodMk hu')
    have he_prev : Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin (k + 1) → AffFun m) =>
        evalAff (pickMinAbove dflt (fun j : Fin k => p.2 j.castSucc) p.1.1 p.1.2) p.1.1) :=
      measurable_evalAff.comp (hprev.prodMk hu')
    have hcond : MeasurableSet {p : ((Fin m → ℝ) × ℝ) × (Fin (k + 1) → AffFun m) |
        p.1.2 < evalAff (p.2 (Fin.last k)) p.1.1 ∧
        (evalAff (p.2 (Fin.last k)) p.1.1 <
          evalAff (pickMinAbove dflt (fun j : Fin k => p.2 j.castSucc) p.1.1 p.1.2) p.1.1 ∨
         ¬ (p.1.2 < evalAff (pickMinAbove dflt (fun j : Fin k => p.2 j.castSucc) p.1.1 p.1.2) p.1.1))} :=
      (measurableSet_lt ht he_cur).inter
        ((measurableSet_lt he_cur he_prev).union (measurableSet_lt ht he_prev).compl)
    exact Measurable.ite hcond hcur hprev

lemma pickMaxBelow_spec {m : ℕ} (dflt : AffFun m) :
    ∀ {k : ℕ} (fs : Fin k → AffFun m) (u' : Fin m → ℝ) (t : ℝ),
      (evalAff dflt u' < t) →
      (pickMaxBelow dflt fs u' t = dflt ∨ ∃ i : Fin k, pickMaxBelow dflt fs u' t = fs i) ∧
      evalAff (pickMaxBelow dflt fs u' t) u' < t ∧
      evalAff dflt u' ≤ evalAff (pickMaxBelow dflt fs u' t) u' ∧
      (∀ i : Fin k, evalAff (fs i) u' < t → evalAff (fs i) u' ≤ evalAff (pickMaxBelow dflt fs u' t) u')
  | 0, _, _, _, hd => ⟨Or.inl rfl, hd, le_refl _, fun i => Fin.elim0 i⟩
  | k + 1, fs, u', t, hd => by
    have ih := pickMaxBelow_spec dflt (fun j : Fin k => fs j.castSucc) u' t hd
    unfold pickMaxBelow
    dsimp only
    split_ifs with h
    · refine ⟨Or.inr ⟨Fin.last k, rfl⟩, h.1, ?_, fun i => ?_⟩
      · rcases h.2 with hlt | hnot
        · exact ih.2.2.1.trans hlt.le
        · exact (hnot ih.2.1).elim
      · refine Fin.lastCases (fun _ => le_refl _) (fun j hi => ?_) i
        rcases h.2 with hlt | hnot
        · exact (ih.2.2.2 j hi).trans hlt.le
        · exact (hnot ih.2.1).elim
    · refine ⟨?_, ih.2.1, ih.2.2.1, fun i => ?_⟩
      · rcases ih.1 with h0 | ⟨j, hj⟩
        · exact Or.inl h0
        · exact Or.inr ⟨j.castSucc, hj⟩
      · refine Fin.lastCases (fun hi => ?_) (fun j hi => ih.2.2.2 j hi) i
        push Not at h
        exact (h hi).1

lemma pickMinAbove_spec {m : ℕ} (dflt : AffFun m) :
    ∀ {k : ℕ} (fs : Fin k → AffFun m) (u' : Fin m → ℝ) (t : ℝ),
      (t < evalAff dflt u') →
      (pickMinAbove dflt fs u' t = dflt ∨ ∃ i : Fin k, pickMinAbove dflt fs u' t = fs i) ∧
      t < evalAff (pickMinAbove dflt fs u' t) u' ∧
      evalAff (pickMinAbove dflt fs u' t) u' ≤ evalAff dflt u' ∧
      (∀ i : Fin k, t < evalAff (fs i) u' → evalAff (pickMinAbove dflt fs u' t) u' ≤ evalAff (fs i) u')
  | 0, _, _, _, hd => ⟨Or.inl rfl, hd, le_refl _, fun i => Fin.elim0 i⟩
  | k + 1, fs, u', t, hd => by
    have ih := pickMinAbove_spec dflt (fun j : Fin k => fs j.castSucc) u' t hd
    unfold pickMinAbove
    dsimp only
    split_ifs with h
    · refine ⟨Or.inr ⟨Fin.last k, rfl⟩, h.1, ?_, fun i => ?_⟩
      · rcases h.2 with hlt | hnot
        · exact hlt.le.trans ih.2.2.1
        · exact (hnot ih.2.1).elim
      · refine Fin.lastCases (fun _ => le_refl _) (fun j hi => ?_) i
        rcases h.2 with hlt | hnot
        · exact hlt.le.trans (ih.2.2.2 j hi)
        · exact (hnot ih.2.1).elim
    · refine ⟨?_, ih.2.1, ih.2.2.1, fun i => ?_⟩
      · rcases ih.1 with h0 | ⟨j, hj⟩
        · exact Or.inl h0
        · exact Or.inr ⟨j.castSucc, hj⟩
      · refine Fin.lastCases (fun hi => ?_) (fun j hi => ih.2.2.2 j hi) i
        push Not at h
        exact (h hi).1

noncomputable def vertDecompTup : ∀ (m : ℕ), ℝ → ∀ (r : ℕ),
    (Fin m → ℝ) × (Fin r → AffFun m) → (Fin (2 ^ m) → (Fin m → ℝ))
  | 0, _, _, _ => fun _ => Fin.elim0
  | m + 1, R, r, p =>
      combineVerts (vertDecompTup m R (r + (r + 2) * (r + 2)) (Fin.init p.1, projTup R p.2))
        (pickMaxBelow (constAff m (-R)) (fTup R p.2) (Fin.init p.1) (p.1 (Fin.last m)))
        (pickMinAbove (constAff m R) (fTup R p.2) (Fin.init p.1) (p.1 (Fin.last m)))

lemma measurable_combineVerts {m : ℕ} :
    Measurable (fun p : (Fin (2 ^ m) → (Fin m → ℝ)) × (AffFun m × AffFun m) =>
      combineVerts p.1 p.2.1 p.2.2) := by
  refine measurable_pi_iff.mpr fun k => ?_
  unfold combineVerts
  split_ifs with hk
  · refine measurable_pi_iff.mpr fun j => ?_
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last]
      exact measurable_evalAff.comp
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_pi_apply (⟨k.1, hk⟩ : Fin (2 ^ m))).comp measurable_fst))
    · intro i
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp
        ((measurable_pi_apply (⟨k.1, hk⟩ : Fin (2 ^ m))).comp measurable_fst)
  · refine measurable_pi_iff.mpr fun j => ?_
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last]
      exact measurable_evalAff.comp
        ((measurable_snd.comp measurable_snd).prodMk
          ((measurable_pi_apply (⟨k.1 - 2 ^ m, sub_pow_lt k hk⟩ : Fin (2 ^ m))).comp measurable_fst))
    · intro i
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp
        ((measurable_pi_apply (⟨k.1 - 2 ^ m, sub_pow_lt k hk⟩ : Fin (2 ^ m))).comp measurable_fst)

lemma measurable_combineVerts_comp {α : Type*} [MeasurableSpace α] {m : ℕ}
    {fW : α → Fin (2 ^ m) → Fin m → ℝ} {flo fhi : α → AffFun m}
    (hW : Measurable fW) (hlo : Measurable flo) (hhi : Measurable fhi) :
    Measurable (fun x => combineVerts (fW x) (flo x) (fhi x)) :=
  measurable_combineVerts.comp (hW.prodMk (hlo.prodMk hhi))

lemma measurable_vertDecompTup (m : ℕ) (R : ℝ) (r : ℕ) :
    Measurable (vertDecompTup m R r) := by
  induction m generalizing r with
  | zero => exact measurable_const
  | succ m ih =>
    have hinit : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin r → AffFun (m + 1)) => Fin.init p.1) :=
      measurable_pi_iff.mpr fun j => (measurable_pi_apply j.castSucc).comp measurable_fst
    have hlast : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin r → AffFun (m + 1)) => p.1 (Fin.last m)) :=
      (measurable_pi_apply (Fin.last m)).comp measurable_fst
    have hW : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin r → AffFun (m + 1)) =>
        vertDecompTup m R (r + (r + 2) * (r + 2)) (Fin.init p.1, projTup R p.2)) :=
      (ih _).comp (hinit.prodMk ((measurable_projTup R).comp measurable_snd))
    have hlo : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin r → AffFun (m + 1)) =>
        pickMaxBelow (constAff m (-R)) (fTup R p.2) (Fin.init p.1) (p.1 (Fin.last m))) :=
      (measurable_pickMaxBelow (constAff m (-R))).comp
        ((hinit.prodMk hlast).prodMk ((measurable_fTup R).comp measurable_snd))
    have hhi : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin r → AffFun (m + 1)) =>
        pickMinAbove (constAff m R) (fTup R p.2) (Fin.init p.1) (p.1 (Fin.last m))) :=
      (measurable_pickMinAbove (constAff m R)).comp
        ((hinit.prodMk hlast).prodMk ((measurable_fTup R).comp measurable_snd))
    have hEq : vertDecompTup (m + 1) R r = fun p =>
        combineVerts (vertDecompTup m R (r + (r + 2) * (r + 2)) (Fin.init p.1, projTup R p.2))
          (pickMaxBelow (constAff m (-R)) (fTup R p.2) (Fin.init p.1) (p.1 (Fin.last m)))
          (pickMinAbove (constAff m R) (fTup R p.2) (Fin.init p.1) (p.1 (Fin.last m))) := rfl
    rw [hEq]
    exact measurable_combineVerts_comp hW hlo hhi

lemma vertDecompTup_eq_vertDecomp : ∀ {m : ℕ} {R : ℝ} {r : ℕ}
    {u : Fin m → ℝ} {hs : Fin r → AffFun m},
    u ∈ openBox m R → u ∉ BadSet m R (Finset.univ.image hs) →
    vertDecompTup m R r (u, hs) = vertDecomp m R (Finset.univ.image hs) u
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, R, r, u, hs, hbox, hgood => by
    have hbox' : Fin.init u ∈ openBox m R := fun j => hbox j.castSucc
    have hgood' : Fin.init u ∉ BadSet m R (projH R (Finset.univ.image hs)) :=
      fun hb => hgood (Set.mem_union_right _ hb)
    have hgood_tup : Fin.init u ∉ BadSet m R (Finset.univ.image (projTup R hs)) := by
      rwa [← BadSet_filter_nonConst, ← projH_eq_filter_projTup]
    have hW_eq : vertDecompTup m R (r + (r + 2) * (r + 2)) (Fin.init u, projTup R hs) =
        vertDecomp m R (projH R (Finset.univ.image hs)) (Fin.init u) := by
      rw [vertDecompTup_eq_vertDecomp hbox' hgood_tup, ← vertDecomp_filter_nonConst,
          ← projH_eq_filter_projTup]
    have hlo_eq : pickMaxBelow (constAff m (-R)) (fTup R hs) (Fin.init u) (u (Fin.last m)) =
        pickFloor R (Finset.univ.image hs) (Fin.init u) (u (Fin.last m)) := by
      have h1 := pickMaxBelow_spec (constAff m (-R)) (fTup R hs) (Fin.init u) (u (Fin.last m))
        (by simpa using (hbox (Fin.last m)).1)
      have h2 := pickFloor_spec (H := Finset.univ.image hs) (Fin.init u) (hbox (Fin.last m)).1
      have h1_in : pickMaxBelow (constAff m (-R)) (fTup R hs) (Fin.init u) (u (Fin.last m)) ∈
          fSet R (Finset.univ.image hs) := by
        rcases h1.1 with heq | ⟨i, heq⟩
        · rw [heq]; exact Finset.mem_union_left _ (by simp)
        · rw [heq, ← image_fTup_eq_fSet]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have h2_in : pickFloor R (Finset.univ.image hs) (Fin.init u) (u (Fin.last m)) ∈
          Finset.univ.image (fTup R hs) := by
        rw [image_fTup_eq_fSet]; exact h2.1
      rcases Finset.mem_image.mp h2_in with ⟨i₂, _, hi₂⟩
      have hle1 : evalAff (pickMaxBelow (constAff m (-R)) (fTup R hs) (Fin.init u) (u (Fin.last m)))
          (Fin.init u) ≤ evalAff (pickFloor R (Finset.univ.image hs) (Fin.init u) (u (Fin.last m)))
          (Fin.init u) := h2.2.2 _ h1_in h1.2.1
      have hle2 : evalAff (pickFloor R (Finset.univ.image hs) (Fin.init u) (u (Fin.last m)))
          (Fin.init u) ≤ evalAff (pickMaxBelow (constAff m (-R)) (fTup R hs) (Fin.init u) (u (Fin.last m)))
          (Fin.init u) := by
        rw [← hi₂]; exact h1.2.2.2 i₂ (hi₂.symm ▸ h2.2.1)
      exact fSet_distinct_on_good hgood h1_in h2.1 (le_antisymm hle1 hle2)
    have hhi_eq : pickMinAbove (constAff m R) (fTup R hs) (Fin.init u) (u (Fin.last m)) =
        pickCeil R (Finset.univ.image hs) (Fin.init u) (u (Fin.last m)) := by
      have h1 := pickMinAbove_spec (constAff m R) (fTup R hs) (Fin.init u) (u (Fin.last m))
        (by simpa using (hbox (Fin.last m)).2)
      have h2 := pickCeil_spec (H := Finset.univ.image hs) (Fin.init u) (hbox (Fin.last m)).2
      have h1_in : pickMinAbove (constAff m R) (fTup R hs) (Fin.init u) (u (Fin.last m)) ∈
          fSet R (Finset.univ.image hs) := by
        rcases h1.1 with heq | ⟨i, heq⟩
        · rw [heq]; exact Finset.mem_union_left _ (by simp)
        · rw [heq, ← image_fTup_eq_fSet]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have h2_in : pickCeil R (Finset.univ.image hs) (Fin.init u) (u (Fin.last m)) ∈
          Finset.univ.image (fTup R hs) := by
        rw [image_fTup_eq_fSet]; exact h2.1
      rcases Finset.mem_image.mp h2_in with ⟨i₂, _, hi₂⟩
      have hle1 : evalAff (pickCeil R (Finset.univ.image hs) (Fin.init u) (u (Fin.last m)))
          (Fin.init u) ≤ evalAff (pickMinAbove (constAff m R) (fTup R hs) (Fin.init u) (u (Fin.last m)))
          (Fin.init u) := h2.2.2 _ h1_in h1.2.1
      have hle2 : evalAff (pickMinAbove (constAff m R) (fTup R hs) (Fin.init u) (u (Fin.last m)))
          (Fin.init u) ≤ evalAff (pickCeil R (Finset.univ.image hs) (Fin.init u) (u (Fin.last m)))
          (Fin.init u) := by
        rw [← hi₂]; exact h1.2.2.2 i₂ (hi₂.symm ▸ h2.2.1)
      exact fSet_distinct_on_good hgood h1_in h2.1 (le_antisymm hle2 hle1)
    unfold vertDecompTup vertDecomp
    rw [hW_eq, hlo_eq, hhi_eq]

lemma measurableSet_splits_pair {m r : ℕ} (R : ℝ) :
    MeasurableSet {p : (Fin m → ℝ) × (AffFun m × (Fin r → AffFun m)) |
      Splits p.2.1 (vertDecompTup m R r (p.1, p.2.2))} := by
  have hV : Measurable (fun p : (Fin m → ℝ) × (AffFun m × (Fin r → AffFun m)) =>
      vertDecompTup m R r (p.1, p.2.2)) :=
    (measurable_vertDecompTup m R r).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hh : Measurable (fun p : (Fin m → ℝ) × (AffFun m × (Fin r → AffFun m)) => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hev : ∀ k : Fin (2 ^ m), Measurable (fun p : (Fin m → ℝ) × (AffFun m × (Fin r → AffFun m)) =>
      evalAff p.2.1 (vertDecompTup m R r (p.1, p.2.2) k)) := fun k =>
    measurable_evalAff.comp (hh.prodMk ((measurable_pi_apply k).comp hV))
  have hEq : {p : (Fin m → ℝ) × (AffFun m × (Fin r → AffFun m)) |
      Splits p.2.1 (vertDecompTup m R r (p.1, p.2.2))} =
      (⋃ k₁ : Fin (2 ^ m), {p | evalAff p.2.1 (vertDecompTup m R r (p.1, p.2.2) k₁) < 0}) ∩
      (⋃ k₂ : Fin (2 ^ m), {p | 0 < evalAff p.2.1 (vertDecompTup m R r (p.1, p.2.2) k₂)}) := by
    ext p; simp [Splits]
  rw [hEq]
  exact (MeasurableSet.iUnion fun k => measurableSet_lt (hev k) measurable_const).inter
    (MeasurableSet.iUnion fun k => measurableSet_lt measurable_const (hev k))

/-- Clarkson random sampling: find a polytope cell with ≥ 1/(2*T(m,r)) mu1-mass and < δ ν-conflict. -/
lemma clarkson_good_cell {m : ℕ} {R : ℝ}
    (mu1 : Measure (Fin m → ℝ)) [IsProbabilityMeasure mu1]
    (hsupp : mu1 (openBox m R) = 1) (hnull : HyperplaneNull mu1)
    (ν : Measure (AffFun m)) [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) :
    let r : ℕ := Nat.ceil (4 * (defBound m : ℝ) / δ) + 1
    ∃ (V₀ : Fin (2 ^ m) → (Fin m → ℝ)) (C : Set (Fin m → ℝ)),
      MeasurableSet C ∧
      (∀ u ∈ C, u ∈ convexHull ℝ (Set.range V₀)) ∧
      1 / (2 * (rangeBound m r : ℝ)) ≤ (mu1 C).toReal ∧
      (ν {h : AffFun m | Splits h V₀}).toReal < δ := by
  intro r
  set νr : Measure (Fin r → AffFun m) := Measure.pi (fun _ : Fin r => ν)
  set νr1 : Measure (Fin (r + 1) → AffFun m) := Measure.pi (fun _ : Fin (r + 1) => ν)
  let badInd (i : Fin (r + 1)) (p : (Fin m → ℝ) × (Fin (r + 1) → AffFun m)) : ℝ≥0∞ :=
    Set.indicator {q : (Fin m → ℝ) × (Fin (r + 1) → AffFun m) |
      Splits (q.2 i) (vertDecompTup m R r (q.1, q.2 ∘ i.succAbove))} 1 p
  let pairInd (p : (Fin m → ℝ) × (AffFun m × (Fin r → AffFun m))) : ℝ≥0∞ :=
    Set.indicator {q : (Fin m → ℝ) × (AffFun m × (Fin r → AffFun m)) |
      Splits q.2.1 (vertDecompTup m R r (q.1, q.2.2))} 1 p
  have hpair_meas : Measurable pairInd :=
    measurable_const.indicator (measurableSet_splits_pair R)
  have hbad_meas : ∀ i : Fin (r + 1), Measurable (badInd i) := by
    intro i
    let e : ((Fin m → ℝ) × (Fin (r + 1) → AffFun m)) →
        ((Fin m → ℝ) × (AffFun m × (Fin r → AffFun m))) :=
      fun p => (p.1, MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => AffFun m) i p.2)
    have he_meas : Measurable e :=
      measurable_fst.prodMk ((MeasurableEquiv.piFinSuccAbove (fun _ => AffFun m) i).measurable.comp measurable_snd)
    have hcomp : badInd i = pairInd ∘ e := by
      ext p; simp only [badInd, pairInd, e, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply]
      rfl
    rw [hcomp]
    exact hpair_meas.comp he_meas
  -- For each i, ∫ badInd i d(mu1 × ν^{r+1}) = ∫ pairInd d(mu1 × (ν × ν^r))
  have hsymm : ∀ i : Fin (r + 1),
      ∫⁻ p, badInd i p ∂(mu1.prod νr1) = ∫⁻ q, pairInd q ∂(mu1.prod (ν.prod νr)) := by
    intro i
    have hmp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => ν) i
    have hmp : MeasurePreserving
        (fun p : (Fin m → ℝ) × (Fin (r + 1) → AffFun m) =>
          (p.1, MeasurableEquiv.piFinSuccAbove (fun _ => AffFun m) i p.2))
        (mu1.prod νr1) (mu1.prod (ν.prod νr)) :=
      (MeasurePreserving.id mu1).prod hmp1
    have hcomp : badInd i = pairInd ∘
        (fun p : (Fin m → ℝ) × (Fin (r + 1) → AffFun m) =>
          (p.1, MeasurableEquiv.piFinSuccAbove (fun _ => AffFun m) i p.2)) := by
      ext p; simp only [badInd, pairInd, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply]
      rfl
    rw [hcomp]
    exact hmp.lintegral_comp hpair_meas
  -- Pointwise bound: for every hs and mu1-a.e. u, ∑ i, badInd i (u, hs) ≤ defBound m
  have hpt_bound : ∀ hs : Fin (r + 1) → AffFun m,
      ∫⁻ u, (∑ i : Fin (r + 1), badInd i (u, hs)) ∂mu1 ≤ (defBound m : ℝ≥0∞) := by
    intro hs
    set H := Finset.univ.image hs
    have hgood_ae : ∀ᵐ u ∂mu1, u ∈ openBox m R ∧ u ∉ BadSet m R H := by
      have h1 : ∀ᵐ u ∂mu1, u ∈ openBox m R := by
        rw [ae_iff]
        have hadd := measure_add_measure_compl (μ := mu1) (measurableSet_openBox m R)
        rw [hsupp, measure_univ] at hadd
        have hinj := ENNReal.add_right_inj ENNReal.one_ne_top (b := mu1 (openBox m R)ᶜ) (c := 0)
        rw [add_zero] at hinj
        exact hinj.mp hadd
      have h2 : ∀ᵐ u ∂mu1, u ∉ BadSet m R H := by
        rw [ae_iff]
        simpa using measure_BadSet_zero R H hnull
      exact h1.and h2
    have hae_le : (fun u => ∑ i : Fin (r + 1), badInd i (u, hs)) ≤ᵐ[mu1] fun _ => (defBound m : ℝ≥0∞) := by
      filter_upwards [hgood_ae] with u ⟨hbox, hgood⟩
      obtain ⟨B, hBH, hBcard, hBeq⟩ := vertDecomp_defining_set hbox hgood
      set Sbad : Finset (Fin (r + 1)) := Finset.univ.filter (fun i =>
        Splits (hs i) (vertDecompTup m R r (u, hs ∘ i.succAbove)))
      have hsum_eq : ∑ i : Fin (r + 1), badInd i (u, hs) = (Sbad.card : ℝ≥0∞) := by
        simp only [badInd, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, Sbad,
          Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [hsum_eq]
      -- Show hs maps Sbad injectively into B
      have hmaps : ∀ i ∈ Sbad, hs i ∈ B := by
        intro i hi
        have hsp : Splits (hs i) (vertDecompTup m R r (u, hs ∘ i.succAbove)) :=
          (Finset.mem_filter.mp hi).2
        by_contra hnotB
        have hsub1 : Finset.univ.image (hs ∘ i.succAbove) ⊆ H := by
          intro h hh; rcases Finset.mem_image.mp hh with ⟨j, _, rfl⟩
          exact Finset.mem_image_of_mem hs (Finset.mem_univ _)
        have hsub2 : B ⊆ Finset.univ.image (hs ∘ i.succAbove) := by
          intro h hhB
          rcases Finset.mem_image.mp (hBH hhB) with ⟨k, _, rfl⟩
          have hki : k ≠ i := fun hEq => hnotB (hEq ▸ hhB)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          exact Finset.mem_image_of_mem (hs ∘ i.succAbove) (Finset.mem_univ j)
        have hgood_sub : u ∉ BadSet m R (Finset.univ.image (hs ∘ i.succAbove)) :=
          fun hb => hgood (BadSet_mono R hsub1 hb)
        rw [vertDecompTup_eq_vertDecomp hbox hgood_sub, hBeq _ hsub2 hsub1] at hsp
        exact not_splits_of_mem hbox hgood (Finset.mem_image_of_mem hs (Finset.mem_univ i)) hsp
      have hinj : Set.InjOn hs (Sbad : Set (Fin (r + 1))) := by
        intro i₁ hi₁ i₂ hi₂ hEq
        by_contra hne
        have hsp : Splits (hs i₁) (vertDecompTup m R r (u, hs ∘ i₁.succAbove)) :=
          (Finset.mem_filter.mp hi₁).2
        -- Since hs i₂ = hs i₁ and i₂ ≠ i₁, image (hs ∘ i₁.succAbove) = H!
        have himg_eq : Finset.univ.image (hs ∘ i₁.succAbove) = H := by
          refine Finset.Subset.antisymm ?_ ?_
          · intro h hh; rcases Finset.mem_image.mp hh with ⟨j, _, rfl⟩
            exact Finset.mem_image_of_mem hs (Finset.mem_univ _)
          · intro h hh; rcases Finset.mem_image.mp hh with ⟨k, _, rfl⟩
            by_cases hk : k = i₁
            · subst hk
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hEq.symm⟩
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
              exact Finset.mem_image_of_mem (hs ∘ i₁.succAbove) (Finset.mem_univ j)
        have hgood_sub : u ∉ BadSet m R (Finset.univ.image (hs ∘ i₁.succAbove)) := by
          rw [himg_eq]; exact hgood
        rw [vertDecompTup_eq_vertDecomp hbox hgood_sub, himg_eq] at hsp
        exact not_splits_of_mem hbox hgood (Finset.mem_image_of_mem hs (Finset.mem_univ i₁)) hsp
      have hcard_le : Sbad.card ≤ defBound m :=
        (Finset.card_le_card_of_injOn hs hmaps hinj).trans hBcard
      exact_mod_cast hcard_le
    calc ∫⁻ u, (∑ i : Fin (r + 1), badInd i (u, hs)) ∂mu1
        ≤ ∫⁻ _u, (defBound m : ℝ≥0∞) ∂mu1 := lintegral_mono_ae hae_le
      _ = (defBound m : ℝ≥0∞) := by simp
  -- Combine symmetry + Tonelli to bound ∫ hs' ∫ u, ν {h | Splits h (V u hs')} ≤ defBound m / (r + 1)
  have htotal :
      ((r + 1 : ℕ) : ℝ≥0∞) * ∫⁻ q, pairInd q ∂(mu1.prod (ν.prod νr)) ≤ (defBound m : ℝ≥0∞) := by
    have hsum_int :
        ∑ i : Fin (r + 1), ∫⁻ p, badInd i p ∂(mu1.prod νr1) =
          ∫⁻ p, (∑ i : Fin (r + 1), badInd i p) ∂(mu1.prod νr1) :=
      (lintegral_finsetSum _ fun i _ => hbad_meas i).symm
    have hsum_meas : Measurable (fun p : (Fin m → ℝ) × (Fin (r + 1) → AffFun m) =>
        ∑ i : Fin (r + 1), badInd i p) :=
      Finset.measurable_sum _ fun i _ => hbad_meas i
    calc ((r + 1 : ℕ) : ℝ≥0∞) * ∫⁻ q, pairInd q ∂(mu1.prod (ν.prod νr))
        = ∑ _i : Fin (r + 1), ∫⁻ q, pairInd q ∂(mu1.prod (ν.prod νr)) := by simp
      _ = ∑ i : Fin (r + 1), ∫⁻ p, badInd i p ∂(mu1.prod νr1) :=
          Finset.sum_congr rfl fun i _ => (hsymm i).symm
      _ = ∫⁻ p, (∑ i : Fin (r + 1), badInd i p) ∂(mu1.prod νr1) := hsum_int
      _ = ∫⁻ hs, ∫⁻ u, (∑ i : Fin (r + 1), badInd i (u, hs)) ∂mu1 ∂νr1 :=
          lintegral_prod_symm _ hsum_meas.aemeasurable
      _ ≤ ∫⁻ _hs, (defBound m : ℝ≥0∞) ∂νr1 := lintegral_mono hpt_bound
      _ = (defBound m : ℝ≥0∞) := by simp
  -- Rewrite ∫ q, pairInd q ∂(mu1 × (ν × νr)) as ∫ hs' ∂νr, ∫ u ∂mu1, ν {h | Splits h (V u hs')}
  have hfub :
      ∫⁻ q, pairInd q ∂(mu1.prod (ν.prod νr)) =
        ∫⁻ hs', (∫⁻ u, ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} ∂mu1) ∂νr := by
    rw [lintegral_prod_symm _ hpair_meas.aemeasurable]
    have hinner_meas : Measurable (fun q : AffFun m × (Fin r → AffFun m) =>
        ∫⁻ u, pairInd (u, q) ∂mu1) := hpair_meas.lintegral_prod_left'
    rw [lintegral_prod_symm _ hinner_meas.aemeasurable]
    refine lintegral_congr fun hs' => ?_
    have h2 : Measurable (fun p : (Fin m → ℝ) × AffFun m => pairInd (p.1, (p.2, hs'))) :=
      hpair_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    calc ∫⁻ h, ∫⁻ u, pairInd (u, (h, hs')) ∂mu1 ∂ν
        = ∫⁻ p, pairInd (p.1, (p.2, hs')) ∂(mu1.prod ν) := (lintegral_prod_symm _ h2.aemeasurable).symm
      _ = ∫⁻ u, ∫⁻ h, pairInd (u, (h, hs')) ∂ν ∂mu1 := lintegral_prod _ h2.aemeasurable
      _ = ∫⁻ u, ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} ∂mu1 := by
          refine lintegral_congr fun u => ?_
          have hset_m : MeasurableSet {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} :=
            (measurableSet_splits_pair R).preimage
              (measurable_const.prodMk (measurable_id.prodMk measurable_const))
          have hind : (fun h => pairInd (u, (h, hs'))) =
              Set.indicator {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} 1 := by
            ext h; simp [pairInd, Set.indicator]
          rw [hind, lintegral_indicator_one hset_m]
  have hmeas_g : Measurable (fun hs' : Fin r → AffFun m =>
      ∫⁻ u, ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} ∂mu1) := by
    have hEq : (fun hs' : Fin r → AffFun m =>
        ∫⁻ u, ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} ∂mu1) =
        fun hs' => ∫⁻ h, ∫⁻ u, pairInd (u, (h, hs')) ∂mu1 ∂ν := by
      funext hs'
      have h2 : Measurable (fun p : (Fin m → ℝ) × AffFun m => pairInd (p.1, (p.2, hs'))) :=
        hpair_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
      symm
      calc ∫⁻ h, ∫⁻ u, pairInd (u, (h, hs')) ∂mu1 ∂ν
          = ∫⁻ p, pairInd (p.1, (p.2, hs')) ∂(mu1.prod ν) := (lintegral_prod_symm _ h2.aemeasurable).symm
        _ = ∫⁻ u, ∫⁻ h, pairInd (u, (h, hs')) ∂ν ∂mu1 := lintegral_prod _ h2.aemeasurable
        _ = ∫⁻ u, ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} ∂mu1 := by
            refine lintegral_congr fun u => ?_
            have hset_m : MeasurableSet {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} :=
              (measurableSet_splits_pair R).preimage
                (measurable_const.prodMk (measurable_id.prodMk measurable_const))
            have hind : (fun h => pairInd (u, (h, hs'))) =
                Set.indicator {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} 1 := by
              ext h; simp [pairInd, Set.indicator]
            rw [hind, lintegral_indicator_one hset_m]
    rw [hEq]
    exact (hpair_meas.lintegral_prod_left').lintegral_prod_left'
  -- Pick a single hs' achieving ≤ defBound m / (r + 1)
  have hex_hs : ∃ hs' : Fin r → AffFun m,
      ∫⁻ u, ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} ∂mu1 ≤
        (defBound m : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞) := by
    by_contra hall
    push Not at hall
    have hgt : (defBound m : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞) <
        ∫⁻ hs', (∫⁻ u, ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} ∂mu1) ∂νr := by
      have hconst_ne : (defBound m : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞) ≠ ∞ :=
        ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)
      have h1 : ∫⁻ _hs', ((defBound m : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞)) ∂νr <
          ∫⁻ hs', (∫⁻ u, ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} ∂mu1) ∂νr := by
        by_contra hle; push Not at hle
        have hf_ne : ∫⁻ _hs', ((defBound m : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞)) ∂νr ≠ ∞ := by
          simpa using hconst_ne
        have hae := ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall fun x => (hall x).le)
          hf_ne hmeas_g.aemeasurable hle
        have hzero : νr {hs' | (defBound m : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞) ≠
            ∫⁻ u, ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} ∂mu1} = 0 := by
          have hae' : ∀ᵐ hs' ∂νr, (defBound m : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞) =
              ∫⁻ u, ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} ∂mu1 := hae
          rwa [ae_iff] at hae'
        have huniv : {hs' : Fin r → AffFun m | (defBound m : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞) ≠
            ∫⁻ u, ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} ∂mu1} = Set.univ := by
          ext hs'; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact (hall hs').ne
        rw [huniv, measure_univ] at hzero
        exact one_ne_zero hzero
      simpa using h1
    rw [← hfub] at hgt
    have hmul : ((r + 1 : ℕ) : ℝ≥0∞) * ((defBound m : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞)) <
        ((r + 1 : ℕ) : ℝ≥0∞) * ∫⁻ q, pairInd q ∂(mu1.prod (ν.prod νr)) := by
      have h := ENNReal.mul_lt_mul_left (by simp : ((r + 1 : ℕ) : ℝ≥0∞) ≠ 0)
        (ENNReal.natCast_ne_top _) hgt
      simpa [mul_comm] using h
    rw [ENNReal.mul_div_cancel (by simp) (ENNReal.natCast_ne_top _)] at hmul
    exact not_lt_of_ge htotal hmul
  rcases hex_hs with ⟨hs', hhs'_bound⟩
  -- Decompose good box points by their vertex tuple V ∈ possibleV m R (image hs')
  set H' := Finset.univ.image hs'
  set PV := possibleV m R H'
  set GoodDom : Set (Fin m → ℝ) := openBox m R \ BadSet m R H'
  have hGood_meas : MeasurableSet GoodDom := (measurableSet_openBox m R).diff (measurableSet_BadSet m R H')
  have hGood_one : mu1 GoodDom = 1 := by
    have hsub : openBox m R ⊆ GoodDom ∪ BadSet m R H' := fun u hu => by
      by_cases hb : u ∈ BadSet m R H'
      · exact Or.inr hb
      · exact Or.inl ⟨hu, hb⟩
    refine le_antisymm (by rw [← measure_univ (μ := mu1)]; exact measure_mono (Set.subset_univ _)) ?_
    calc (1 : ℝ≥0∞) = mu1 (openBox m R) := hsupp.symm
      _ ≤ mu1 (GoodDom ∪ BadSet m R H') := measure_mono hsub
      _ ≤ mu1 GoodDom + mu1 (BadSet m R H') := measure_union_le _ _
      _ = mu1 GoodDom := by rw [measure_BadSet_zero R H' hnull, add_zero]
  let cell (V : Fin (2 ^ m) → (Fin m → ℝ)) : Set (Fin m → ℝ) :=
    GoodDom ∩ {u | vertDecompTup m R r (u, hs') = V}
  have hcell_meas : ∀ V, MeasurableSet (cell V) := fun V =>
    hGood_meas.inter ((measurableSet_singleton V).preimage
      ((measurable_vertDecompTup m R r).comp (measurable_id.prodMk measurable_const)))
  have hcell_disj : (PV : Set _).PairwiseDisjoint cell := by
    intro V₁ _ V₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hcell_union : (⋃ V ∈ PV, cell V) = GoodDom := by
    ext u
    simp only [Set.mem_iUnion, cell, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, _, hu, _⟩; exact hu
    · intro hu
      have hmem : vertDecomp m R H' u ∈ PV := vertDecomp_mem_possibleV hu.1 hu.2
      exact ⟨vertDecomp m R H' u, hmem, hu, vertDecompTup_eq_vertDecomp hu.1 hu.2⟩
  have hsum_cells : ∑ V ∈ PV, mu1 (cell V) = 1 := by
    rw [← measure_biUnion_finset hcell_disj (fun V _ => hcell_meas V), hcell_union, hGood_one]
  -- Integral bound over PV cells
  have hsum_conf : ∑ V ∈ PV, mu1 (cell V) * ν {h : AffFun m | Splits h V} ≤
      (defBound m : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞) := by
    calc ∑ V ∈ PV, mu1 (cell V) * ν {h : AffFun m | Splits h V}
        = ∑ V ∈ PV, ∫⁻ u in cell V, ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} ∂mu1 := by
          refine Finset.sum_congr rfl fun V _ => ?_
          have hcon : Set.EqOn
              (fun u => ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))})
              (fun _ => ν {h : AffFun m | Splits h V}) (cell V) :=
            fun u hu => by dsimp only; rw [hu.2]
          rw [setLIntegral_congr_fun (hcell_meas V) hcon, setLIntegral_const, mul_comm]
      _ = ∫⁻ u in ⋃ V ∈ PV, cell V, ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} ∂mu1 :=
          (lintegral_biUnion_finset hcell_disj (fun V _ => hcell_meas V) _).symm
      _ ≤ ∫⁻ u, ν {h : AffFun m | Splits h (vertDecompTup m R r (u, hs'))} ∂mu1 :=
          setLIntegral_le_lintegral _ _
      _ ≤ (defBound m : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞) := hhs'_bound
  -- Convert to ℝ and apply Markov + Pigeonhole
  have hsum_cellsR : ∑ V ∈ PV, (mu1 (cell V)).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun V _ => measure_ne_top mu1 _), hsum_cells, ENNReal.toReal_one]
  have hsum_confR : ∑ V ∈ PV, (mu1 (cell V)).toReal * (ν {h : AffFun m | Splits h V}).toReal ≤ δ / 4 := by
    have h1 : ∑ V ∈ PV, (mu1 (cell V)).toReal * (ν {h : AffFun m | Splits h V}).toReal =
        (∑ V ∈ PV, mu1 (cell V) * ν {h : AffFun m | Splits h V}).toReal := by
      rw [ENNReal.toReal_sum (fun V _ => ENNReal.mul_ne_top (measure_ne_top mu1 _) (measure_ne_top ν _))]
      refine Finset.sum_congr rfl fun V _ => (ENNReal.toReal_mul).symm
    rw [h1]
    have hdiv_ne : (defBound m : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞) ≠ ∞ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)
    have h2 : (∑ V ∈ PV, mu1 (cell V) * ν {h : AffFun m | Splits h V}).toReal ≤
        (defBound m : ℝ) / ((r + 1 : ℕ) : ℝ) := by
      calc _ ≤ ((defBound m : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞)).toReal :=
            ENNReal.toReal_mono hdiv_ne hsum_conf
        _ = (defBound m : ℝ) / ((r + 1 : ℕ) : ℝ) := by
            rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    refine h2.trans ?_
    have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hr_pos]
    have hceil : 4 * (defBound m : ℝ) / δ ≤ (r : ℝ) := by
      have := Nat.le_ceil (4 * (defBound m : ℝ) / δ)
      have h1' : (Nat.ceil (4 * (defBound m : ℝ) / δ) : ℝ) ≤ (r : ℝ) := by
        simp only [r]; push_cast; linarith
      linarith
    have hmul := (div_le_iff₀ hδ).mp hceil
    push_cast
    nlinarith
  set PV_good := PV.filter (fun V => (ν {h : AffFun m | Splits h V}).toReal ≤ δ / 2)
  set PV_bad := PV.filter (fun V => ¬ (ν {h : AffFun m | Splits h V}).toReal ≤ δ / 2)
  have hbad_le : ∑ V ∈ PV_bad, (mu1 (cell V)).toReal ≤ 1 / 2 := by
    have h1 : (δ / 2) * ∑ V ∈ PV_bad, (mu1 (cell V)).toReal ≤ δ / 4 := by
      rw [Finset.mul_sum]
      calc ∑ V ∈ PV_bad, (δ / 2) * (mu1 (cell V)).toReal
          ≤ ∑ V ∈ PV_bad, (mu1 (cell V)).toReal * (ν {h : AffFun m | Splits h V}).toReal := by
            refine Finset.sum_le_sum fun V hV => ?_
            have hgt : δ / 2 < (ν {h : AffFun m | Splits h V}).toReal :=
              lt_of_not_ge (Finset.mem_filter.mp hV).2
            nlinarith [ENNReal.toReal_nonneg (a := mu1 (cell V))]
        _ ≤ ∑ V ∈ PV, (mu1 (cell V)).toReal * (ν {h : AffFun m | Splits h V}).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        _ ≤ δ / 4 := hsum_confR
    nlinarith
  have hgood_ge : (1 : ℝ) / 2 ≤ ∑ V ∈ PV_good, (mu1 (cell V)).toReal := by
    have hdisj : Disjoint PV_good PV_bad := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : PV_good ∪ PV_bad = PV := by
      ext V; simp only [Finset.mem_union, PV_good, PV_bad, Finset.mem_filter]; tauto
    have hsplit : ∑ V ∈ PV_good, (mu1 (cell V)).toReal + ∑ V ∈ PV_bad, (mu1 (cell V)).toReal = 1 := by
      rw [← Finset.sum_union hdisj, hunion, hsum_cellsR]
    linarith
  have hPV_good_ne : PV_good.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hgood_ge; norm_num at hgood_ge
  obtain ⟨V₀, hV₀_in, hV₀_max⟩ :=
    PV_good.exists_max_image (fun V => (mu1 (cell V)).toReal) hPV_good_ne
  have hPV_card : PV_good.card ≤ rangeBound m r := by
    calc PV_good.card ≤ PV.card := Finset.card_filter_le _ _
      _ ≤ rangeBound m H'.card := possibleV_card_le m R H'
      _ ≤ rangeBound m r := rangeBound_mono m (Finset.card_image_le.trans_eq (by simp))
  have hV₀_mass : 1 / (2 * (rangeBound m r : ℝ)) ≤ (mu1 (cell V₀)).toReal := by
    have hsum_le : (1 : ℝ) / 2 ≤ (PV_good.card : ℝ) * (mu1 (cell V₀)).toReal := by
      calc (1 : ℝ) / 2 ≤ ∑ V ∈ PV_good, (mu1 (cell V)).toReal := hgood_ge
        _ ≤ ∑ _V ∈ PV_good, (mu1 (cell V₀)).toReal := Finset.sum_le_sum hV₀_max
        _ = (PV_good.card : ℝ) * (mu1 (cell V₀)).toReal := by simp
    have hT_pos : (0 : ℝ) < (rangeBound m r : ℝ) := Nat.cast_pos.mpr (rangeBound_pos m r)
    rw [div_le_iff₀ (by positivity)]
    have hcardR : (PV_good.card : ℝ) ≤ (rangeBound m r : ℝ) := by exact_mod_cast hPV_card
    have hle2 : (PV_good.card : ℝ) * (mu1 (cell V₀)).toReal ≤
        (rangeBound m r : ℝ) * (mu1 (cell V₀)).toReal :=
      mul_le_mul_of_nonneg_right hcardR ENNReal.toReal_nonneg
    linarith
  have hV₀_conf : (ν {h : AffFun m | Splits h V₀}).toReal < δ := by
    have := (Finset.mem_filter.mp hV₀_in).2
    linarith
  refine ⟨V₀, cell V₀, hcell_meas V₀, ?_, hV₀_mass, hV₀_conf⟩
  intro u hu
  have hEq : V₀ = vertDecomp m R H' u :=
    hu.2.symm.trans (vertDecompTup_eq_vertDecomp hu.1.1 hu.1.2)
  rw [hEq]
  exact mem_convexHull_vertDecomp hu.1.1 hu.1.2


/-! Part 3: Determinant Affine Functions, Shear Projections, and Cramer's Identity -/

def detAff {m : ℕ} (xs : Fin m → (Fin (m + 1) → ℝ)) : AffFun m :=
  (fun i : Fin m =>
      (-1 : ℝ) ^ (i : ℕ) * Matrix.det (Matrix.of fun r c => xs r (i.castSucc.succAbove c)),
   (-1 : ℝ) ^ m * Matrix.det (Matrix.of fun r c => xs r ((Fin.last m).succAbove c)))

lemma evalAff_detAff {m : ℕ} (xs : Fin m → (Fin (m + 1) → ℝ)) (w : Fin m → ℝ) :
    evalAff (detAff xs) w = Matrix.det (Matrix.of (Fin.cons (Fin.snoc w 1) xs)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_castSucc]
  simp only [evalAff, detAff, Matrix.of_apply, Fin.cons_zero, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : (Matrix.of (Fin.cons (Fin.snoc w 1) xs)).submatrix Fin.succ i.castSucc.succAbove =
      Matrix.of (fun r c => xs r (i.castSucc.succAbove c)) := by
    ext r c; simp [Matrix.submatrix]
  rw [hsub]; ring

lemma measurable_matrix_det {n : ℕ} :
    Measurable (fun M : Fin n → Fin n → ℝ => Matrix.det (Matrix.of M)) := by
  have hEq : (fun M : Fin n → Fin n → ℝ => Matrix.det (Matrix.of M)) =
      fun M => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i ∈ Finset.univ, M (σ i) i := by
    funext M
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by
      rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [hEq]
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine measurable_const.mul ?_
  exact Finset.measurable_prod Finset.univ fun i _ =>
    (measurable_pi_apply i).comp (measurable_pi_apply (σ i))

lemma measurable_detAff {m : ℕ} :
    Measurable (detAff (m := m)) := by
  unfold detAff
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_iff.mpr fun i => ?_
    refine measurable_const.mul (measurable_matrix_det.comp ?_)
    refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
    exact (measurable_pi_apply (i.castSucc.succAbove c)).comp (measurable_pi_apply r)
  · refine measurable_const.mul (measurable_matrix_det.comp ?_)
    refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
    exact (measurable_pi_apply ((Fin.last m).succAbove c)).comp (measurable_pi_apply r)

def shearProj {m : ℕ} (w : Fin m → ℝ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x j := x j.castSucc - w j * x (Fin.last m)
  map_add' x y := by ext j; simp only [Pi.add_apply]; ring
  map_smul' r x := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma measurable_shearProj {m : ℕ} (w : Fin m → ℝ) :
    Measurable (shearProj w) := by
  refine measurable_pi_iff.mpr fun j => ?_
  exact (measurable_pi_apply j.castSucc).sub (measurable_const.mul (measurable_pi_apply (Fin.last m)))

lemma shearProj_snoc_zero {m : ℕ} (w : Fin m → ℝ) (y : Fin m → ℝ) :
    shearProj w (Fin.snoc y 0) = y := by
  ext j; simp [shearProj]

lemma hyperplaneNull_map_shearProj {m : ℕ} {μ : Measure (Fin (m + 1) → ℝ)}
    (hnull : HyperplaneNull μ) (w : Fin m → ℝ) :
    HyperplaneNull (μ.map (shearProj w)) := by
  intro f c hf
  have hmeas : MeasurableSet {y : Fin m → ℝ | f y = c} :=
    (isClosed_eq f.continuous_of_finiteDimensional continuous_const).measurableSet
  rw [Measure.map_apply (measurable_shearProj w) hmeas]
  have hne : f.comp (shearProj w) ≠ 0 := by
    intro h0
    apply hf
    refine LinearMap.ext fun y => ?_
    have := congrArg (fun g : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ => g (Fin.snoc y 0)) h0
    simpa [shearProj_snoc_zero] using this
  exact hnull (f.comp (shearProj w)) c hne

def shearMat {m : ℕ} (w : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun r c =>
    if r = c then 1
    else if r = Fin.last m then
      if hc : c.1 < m then -(w ⟨c.1, hc⟩) else 0
    else 0

lemma det_shearMat {m : ℕ} (w : Fin m → ℝ) : Matrix.det (shearMat w) = 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1)))]
  · simp [shearMat]
  · intro σ _ hσ
    have hex : ∃ i : Fin (m + 1), (σ i).1 < i.1 := by
      by_contra hall
      push Not at hall
      have hsum : ∑ i : Fin (m + 1), i.1 = ∑ i : Fin (m + 1), (σ i).1 :=
        (Equiv.sum_comp σ (fun i : Fin (m + 1) => i.1)).symm
      have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (fun i _ => hall i)).mp hsum
      apply hσ
      ext i
      exact (heq i (Finset.mem_univ i)).symm
    rcases hex with ⟨i, hi⟩
    have hzero : shearMat w (σ i) i = 0 := by
      have hne1 : σ i ≠ i := fun h => by rw [h] at hi; exact lt_irrefl _ hi
      have hne2 : σ i ≠ Fin.last m := fun h => by
        rw [h, Fin.val_last] at hi
        have := i.2; omega
      simp [shearMat, hne1, hne2]
    have hprod : ∏ j : Fin (m + 1), shearMat w (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    simp [hprod]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma det_shear_eq {m : ℕ} (w : Fin m → ℝ) (xs : Fin m → (Fin (m + 1) → ℝ)) :
    Matrix.det (Matrix.of (Fin.cons (Fin.snoc w 1) xs)) =
      (-1 : ℝ) ^ m * Matrix.det (Matrix.of fun i : Fin m => shearProj w (xs i)) := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of (Fin.cons (Fin.snoc w 1) xs)
  have hmul : Matrix.det M = Matrix.det (M * shearMat w) := by
    rw [Matrix.det_mul, det_shearMat, mul_one]
  rw [hmul, Matrix.det_succ_row_zero]
  have hrow0 : ∀ j : Fin (m + 1), (M * shearMat w) 0 j = if j = Fin.last m then 1 else 0 := by
    intro j
    rw [Matrix.mul_apply]
    refine Fin.lastCases ?_ (fun c => ?_) j
    · simp only [ite_true]
      rw [Finset.sum_eq_single (Fin.last m)]
      · simp [M, shearMat]
      · intro k _ hk; simp [shearMat, hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hne : c.castSucc ≠ Fin.last m := Fin.castSucc_lt_last c |>.ne
      simp only [ite_eq_right hne]
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ i : Fin m, M 0 i.castSucc * shearMat w i.castSucc c.castSucc = w c := by
        rw [Finset.sum_eq_single c]
        · simp [M, shearMat]
        · intro i _ hic
          have : i.castSucc ≠ c.castSucc := fun h => hic (Fin.castSucc_inj.mp h)
          have hneL : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
          simp [shearMat, this, hneL]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : M 0 (Fin.last m) * shearMat w (Fin.last m) c.castSucc = -w c := by
        have hne' : Fin.last m ≠ c.castSucc := hne.symm
        simp [M, shearMat, hne', c.2]
      linarith
  rw [Finset.sum_eq_single (Fin.last m)]
  · rw [hrow0 (Fin.last m)]
    simp only [ite_true, Fin.val_last, mul_one]
    congr 1
    apply congrArg Matrix.det
    ext i c
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply, shearProj,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hsucc_last : (Fin.last m).succAbove c = c.castSucc := congrFun Fin.succAbove_last c
    rw [hsucc_last, Fin.sum_univ_castSucc]
    have h1 : ∑ k : Fin m, M i.succ k.castSucc * shearMat w k.castSucc c.castSucc = xs i c.castSucc := by
      rw [Finset.sum_eq_single c]
      · simp [M, shearMat]
      · intro k _ hkc
        have : k.castSucc ≠ c.castSucc := fun h => hkc (Fin.castSucc_inj.mp h)
        have hneL : k.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last k).ne
        simp [shearMat, this, hneL]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : M i.succ (Fin.last m) * shearMat w (Fin.last m) c.castSucc =
        -(w c * xs i (Fin.last m)) := by
      have hne' : Fin.last m ≠ c.castSucc := (Fin.castSucc_lt_last c).ne'
      simp [M, shearMat, hne', c.2]; ring
    linarith
  · intro j _ hj
    rw [hrow0 j, ite_eq_right hj]; ring
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma det_cons_eq_last_mul_evalAff {m : ℕ} (x : Fin (m + 1) → ℝ)
    (hx : x (Fin.last m) ≠ 0) (xs : Fin m → (Fin (m + 1) → ℝ)) :
    Matrix.det (Matrix.of (Fin.cons x xs)) =
      x (Fin.last m) * evalAff (detAff xs) (fun j : Fin m => x j.castSucc / x (Fin.last m)) := by
  rw [evalAff_detAff]
  let w : Fin m → ℝ := fun j => x j.castSucc / x (Fin.last m)
  have hx_eq : x = x (Fin.last m) • Fin.snoc w 1 := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, w]
      exact (mul_div_cancel₀ _ hx).symm
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of (Fin.cons (Fin.snoc w 1) xs)
  have hmat : Matrix.of (Fin.cons x xs) =
      Matrix.updateRow B 0 (x (Fin.last m) • Fin.snoc w 1) := by
    ext r c
    refine Fin.cases ?_ (fun i => ?_) r
    · simp only [Matrix.of_apply, Fin.cons_zero, Matrix.updateRow_self]
      exact congrFun hx_eq c
    · simp only [Matrix.of_apply, Fin.cons_succ, Matrix.updateRow_ne (Fin.succ_ne_zero i), B]
  have hB : Matrix.updateRow B 0 (Fin.snoc w 1) = B := by
    ext r c
    refine Fin.cases (by simp [B]) (fun i => by simp [B]) r
  rw [hmat, Matrix.det_updateRow_smul, hB]

def cramerCoeff {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ)) (k : Fin (d + 1)) : ℝ :=
  (-1 : ℝ) ^ (k : ℕ) * Matrix.det (Matrix.of fun i : Fin d => v (k.succAbove i))

lemma cramer_sum_zero {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ)) :
    ∑ k : Fin (d + 1), cramerCoeff v k • v k = 0 := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun r c => Fin.cases (v r j) (fun i => v r i) c
  have hdet0 : Matrix.det M = 0 :=
    Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j).symm fun r => by simp [M]
  rw [Matrix.det_succ_column_zero] at hdet0
  rw [← hdet0]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsub : M.submatrix k.succAbove Fin.succ = Matrix.of (fun i : Fin d => v (k.succAbove i)) := by
    ext r c; simp [M, Matrix.submatrix_apply]
  simp only [cramerCoeff, M, Matrix.of_apply, Fin.cases_zero, hsub]
  ring

lemma mem_convexHull_zero_of_same_sign_cramer {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ))
    (hsame : (∀ k, 0 < cramerCoeff v k) ∨ (∀ k, cramerCoeff v k < 0)) :
    (0 : Fin d → ℝ) ∈ convexHull ℝ (Set.range v) := by
  have hsum0 := cramer_sum_zero v
  rcases hsame with hpos | hneg
  · set S := ∑ k : Fin (d + 1), cramerCoeff v k
    have hS : 0 < S := Finset.sum_pos (fun k _ => hpos k) Finset.univ_nonempty
    rw [convexHull_eq]
    refine ⟨Fin (d + 1), Finset.univ, fun k => cramerCoeff v k / S, v,
      fun k _ => div_nonneg (hpos k).le hS.le, ?_, fun k _ => ⟨k, rfl⟩, ?_⟩
    · rw [← Finset.sum_div, div_self hS.ne']
    · rw [Finset.centerMass_eq_of_sum_1 _ _ (by rw [← Finset.sum_div, div_self hS.ne'])]
      have : ∑ k : Fin (d + 1), (cramerCoeff v k / S) • v k =
          S⁻¹ • ∑ k : Fin (d + 1), cramerCoeff v k • v k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [div_eq_inv_mul, mul_smul]
      rw [this, hsum0, smul_zero]
  · set S := ∑ k : Fin (d + 1), (-cramerCoeff v k)
    have hS : 0 < S := Finset.sum_pos (fun k _ => neg_pos.mpr (hneg k)) Finset.univ_nonempty
    rw [convexHull_eq]
    refine ⟨Fin (d + 1), Finset.univ, fun k => (-cramerCoeff v k) / S, v,
      fun k _ => div_nonneg (neg_pos.mpr (hneg k)).le hS.le, ?_, fun k _ => ⟨k, rfl⟩, ?_⟩
    · rw [← Finset.sum_div, div_self hS.ne']
    · rw [Finset.centerMass_eq_of_sum_1 _ _ (by rw [← Finset.sum_div, div_self hS.ne'])]
      have : ∑ k : Fin (d + 1), ((-cramerCoeff v k) / S) • v k =
          (-S⁻¹) • ∑ k : Fin (d + 1), cramerCoeff v k • v k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => by
          rw [neg_div, div_eq_inv_mul, ← neg_mul, mul_smul]
      rw [this, hsum0, smul_zero]

lemma not_mem_convexHull_zero_of_mixed_sign_cramer {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ))
    (h0 : cramerCoeff v 0 ≠ 0)
    (hmix : (∃ k₁, 0 < cramerCoeff v k₁) ∧ (∃ k₂, cramerCoeff v k₂ < 0)) :
    (0 : Fin d → ℝ) ∉ convexHull ℝ (Set.range v) := by
  intro hmem
  rw [convexHull_eq] at hmem
  rcases hmem with ⟨ι, s, w, z, hw0, hw1, hz, hcomb⟩
  have hidx : ∀ a ∈ s, ∃ k : Fin (d + 1), v k = z a := fun a ha => hz a ha
  choose idx hidx_eq using hidx
  let wt : Fin (d + 1) → ℝ := fun k => ∑ a ∈ s.attach, if idx a.1 a.2 = k then w a.1 else 0
  have hwt_nn : ∀ k, 0 ≤ wt k := fun k =>
    Finset.sum_nonneg fun a _ => by split_ifs; exact hw0 a.1 a.2; exact le_refl 0
  have hwt_sum : ∑ k : Fin (d + 1), wt k = 1 := by
    simp only [wt]; rw [Finset.sum_comm]
    calc ∑ a ∈ s.attach, ∑ k : Fin (d + 1), (if idx a.1 a.2 = k then w a.1 else 0)
        = ∑ a ∈ s.attach, w a.1 := Finset.sum_congr rfl fun a _ => by simp
      _ = ∑ a ∈ s, w a := Finset.sum_attach s w
      _ = 1 := hw1
  have hwt_comb : ∑ k : Fin (d + 1), wt k • v k = 0 := by
    rw [← hcomb, Finset.centerMass_eq_of_sum_1 _ _ hw1]
    simp only [wt, Finset.sum_smul]
    rw [Finset.sum_comm]
    calc ∑ a ∈ s.attach, ∑ k : Fin (d + 1), (if idx a.1 a.2 = k then w a.1 else 0) • v k
        = ∑ a ∈ s.attach, w a.1 • z a.1 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (idx a.1 a.2)]
          · simp [hidx_eq a.1 a.2]
          · intro k _ hne; simp [Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
      _ = ∑ a ∈ s, w a • z a := Finset.sum_attach s (fun a => w a • z a)
  -- Show D(0) * wt k = wt 0 * D(k) for all k using invertibility of A := (v (0.succAbove i))
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i : Fin d => v ((0 : Fin (d + 1)).succAbove i)
  have hdetA : Matrix.det A ≠ 0 := by
    simpa [cramerCoeff, A] using h0
  let u : Fin d → ℝ := fun i =>
    cramerCoeff v 0 * wt ((0 : Fin (d + 1)).succAbove i) -
    wt 0 * cramerCoeff v ((0 : Fin (d + 1)).succAbove i)
  have huA : Matrix.vecMul u A = 0 := by
    ext j
    have h1 := congrFun hwt_comb j
    have h2 := congrFun (cramer_sum_zero v) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_succ] at h1 h2
    simp only [Matrix.vecMul, dotProduct, u, A, Matrix.of_apply, Fin.succAbove_zero, Pi.zero_apply]
    have hcomb' : ∑ i : Fin d, (cramerCoeff v 0 * wt i.succ - wt 0 * cramerCoeff v i.succ) * v i.succ j =
        cramerCoeff v 0 * (∑ i : Fin d, wt i.succ * v i.succ j) -
        wt 0 * (∑ i : Fin d, cramerCoeff v i.succ * v i.succ j) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    have h1' : ∑ i : Fin d, wt i.succ * v i.succ j = -(wt 0 * v 0 j) := by linarith
    have h2' : ∑ i : Fin d, cramerCoeff v i.succ * v i.succ j = -(cramerCoeff v 0 * v 0 j) := by linarith
    rw [hcomb', h1', h2']; ring
  have hu0 : u = 0 := by
    have hunit : IsUnit (Matrix.det A) := isUnit_iff_ne_zero.mpr hdetA
    have hmul := congrArg (fun x => Matrix.vecMul x A⁻¹) huA
    rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hunit,
      Matrix.vecMul_one] at hmul
    exact hmul
  have hprop : ∀ k : Fin (d + 1), cramerCoeff v 0 * wt k = wt 0 * cramerCoeff v k := by
    intro k
    refine Fin.cases (by ring) (fun i => ?_) k
    have hi := congrFun hu0 i
    simp only [u, Fin.succAbove_zero, Pi.zero_apply] at hi
    linarith
  have hwt0_pos : 0 < wt 0 := by
    have hne : wt 0 ≠ 0 := by
      intro hz0
      have hall0 : ∀ k, wt k = 0 := fun k => by
        have hk := hprop k
        rw [hz0, zero_mul] at hk
        exact (mul_eq_zero.mp hk).resolve_left h0
      have : ∑ k : Fin (d + 1), wt k = 0 := Finset.sum_eq_zero fun k _ => hall0 k
      linarith
    exact lt_of_le_of_ne (hwt_nn 0) hne.symm
  rcases hmix with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  have he1 := hprop k₁
  have he2 := hprop k₂
  have hw1_nn := hwt_nn k₁
  have hw2_nn := hwt_nn k₂
  rcases lt_or_gt_of_ne h0 with h0n | h0p <;> nlinarith

lemma mem_convexHull_translate_iff {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ)) (q : Fin d → ℝ) :
    q ∈ convexHull ℝ (Set.range v) ↔ (0 : Fin d → ℝ) ∈ convexHull ℝ (Set.range (fun i => v i - q)) := by
  let f : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) := AffineEquiv.vaddConst ℝ (-q) |>.toAffineMap
  have himg : f '' Set.range v = Set.range (fun i => v i - q) := by
    ext y; simp only [Set.mem_image, Set.mem_range, f, AffineEquiv.coe_toAffineMap,
      AffineEquiv.vaddConst_apply, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, by abel⟩
    · rintro ⟨i, rfl⟩; exact ⟨v i, ⟨i, rfl⟩, by abel⟩
  rw [← himg, ← AffineMap.image_convexHull]
  constructor
  · intro hq; exact ⟨q, hq, by simp [f]⟩
  · rintro ⟨x, hx, hfx⟩
    have hxEq : x = q := by
      simp only [f, AffineEquiv.coe_toAffineMap, AffineEquiv.vaddConst_apply, vadd_eq_add] at hfx
      ext j; have := congrFun hfx j; simp at this; linarith
    rwa [← hxEq]

lemma evalAff_pos_of_mem_convexHull {m : ℕ} (h : AffFun m) (V : Fin (2 ^ m) → (Fin m → ℝ))
    {u : Fin m → ℝ} (hu : u ∈ convexHull ℝ (Set.range V))
    (hpos : ∀ k, 0 < evalAff h (V k)) : 0 < evalAff h u := by
  rw [convexHull_eq] at hu
  rcases hu with ⟨ι, s, w, z, hw0, hw1, hz, hcomb⟩
  have hcomb' : ∑ i ∈ s, w i • z i = u := by
    rw [← hcomb, Finset.centerMass_eq_of_sum_1 _ _ hw1]
  have hev : evalAff h u = ∑ i ∈ s, w i * evalAff h (z i) := by
    rw [← hcomb']
    simp only [evalAff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hev]
  have hne : ∃ i ∈ s, 0 < w i := by
    by_contra hall; push Not at hall
    have h0 : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hw0 i hi)
    linarith
  rcases hne with ⟨i₀, hi₀, hw_pos⟩
  have hzi : ∀ i ∈ s, 0 < evalAff h (z i) := fun i hi => by
    rcases hz i hi with ⟨k, hk⟩; rw [← hk]; exact hpos k
  exact Finset.sum_pos' (fun i hi => mul_nonneg (hw0 i hi) (hzi i hi).le)
    ⟨i₀, hi₀, mul_pos hw_pos (hzi i₀ hi₀)⟩

lemma evalAff_neg_of_mem_convexHull {m : ℕ} (h : AffFun m) (V : Fin (2 ^ m) → (Fin m → ℝ))
    {u : Fin m → ℝ} (hu : u ∈ convexHull ℝ (Set.range V))
    (hneg : ∀ k, evalAff h (V k) < 0) : evalAff h u < 0 := by
  have hneg_h : ∀ k, 0 < evalAff (-h.1, -h.2) (V k) := fun k => by
    have : evalAff (-h.1, -h.2) (V k) = -evalAff h (V k) := by
      simp [evalAff, Finset.sum_neg_distrib]; ring
    linarith [hneg k]
  have hpos := evalAff_pos_of_mem_convexHull (-h.1, -h.2) V hu hneg_h
  have : evalAff (-h.1, -h.2) u = -evalAff h u := by
    simp [evalAff, Finset.sum_neg_distrib]; ring
  linarith

/-! Part 4: Same-Sign Determinant Lemma by Induction on Dimension -/

lemma hyperplaneNull_restrict_smul {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (hnull : HyperplaneNull μ) (S : Set (Fin d → ℝ)) (c : ℝ≥0∞) :
    HyperplaneNull (c • μ.restrict S) := by
  intro f a hf
  have hle : (μ.restrict S) {x | f x = a} ≤ μ {x | f x = a} := Measure.restrict_le_self _
  have hz : (μ.restrict S) {x | f x = a} = 0 := le_antisymm (hle.trans (hnull f a hf).le) bot_le
  simp [hz]

lemma isProbabilityMeasure_normRestrict {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {S : Set α} (hS : μ S ≠ 0) :
    IsProbabilityMeasure ((μ S)⁻¹ • μ.restrict S) := by
  constructor
  simp [ENNReal.inv_mul_cancel hS (measure_ne_top μ S)]

lemma isProbabilityMeasure_map_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) := by
  constructor
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]

lemma pi_pi_prob {n d : ℕ} (ν : Fin n → Measure (Fin d → ℝ))
    (hprob : ∀ j, IsProbabilityMeasure (ν j)) (W : Fin n → Set (Fin d → ℝ)) :
    Measure.pi ν (Set.univ.pi W) = ∏ j : Fin n, ν j (W j) := by
  have : ∀ j, IsProbabilityMeasure (ν j) := hprob
  exact Measure.pi_pi ν W

lemma iter_same_sign_shear {n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ih_dim : ∀ (ν : Fin n → Measure (Fin n → ℝ)),
      (∀ j, IsProbabilityMeasure (ν j)) →
      (∀ j, HyperplaneNull (ν j)) →
      ∃ (U : Fin n → Set (Fin n → ℝ)) (s : Bool),
        (∀ j, MeasurableSet (U j)) ∧
        (∀ j, γ ≤ (ν j (U j)).toReal) ∧
        ∀ (ys : Fin n → (Fin n → ℝ)), (∀ j, ys j ∈ U j) →
          if s then 0 < Matrix.det (Matrix.of ys) else Matrix.det (Matrix.of ys) < 0)
    (μs : Fin n → Measure (Fin (n + 1) → ℝ))
    (hprob : ∀ j, IsProbabilityMeasure (μs j))
    (hnull : ∀ j, HyperplaneNull (μs j)) :
    ∀ (M : ℕ) (pts : Fin M → (Fin n → ℝ)),
      ∃ (W : Fin n → Set (Fin (n + 1) → ℝ)) (sgn : Fin M → Bool),
        (∀ j, MeasurableSet (W j)) ∧
        (∀ j, γ ^ M ≤ (μs j (W j)).toReal) ∧
        ∀ (t : Fin M) (xs : Fin n → (Fin (n + 1) → ℝ)), (∀ j, xs j ∈ W j) →
          if sgn t then 0 < Matrix.det (Matrix.of fun j => shearProj (pts t) (xs j))
          else Matrix.det (Matrix.of fun j => shearProj (pts t) (xs j)) < 0
  | 0, _ =>
      ⟨fun _ => Set.univ, Fin.elim0, fun _ => MeasurableSet.univ,
       fun j => by have := hprob j; simp, fun t => t.elim0⟩
  | M + 1, pts => by
      obtain ⟨W_prev, sgn_prev, hW_meas, hW_mass, hW_sgn⟩ :=
        iter_same_sign_shear hγ0 hγ1 ih_dim μs hprob hnull M (fun t => pts t.castSucc)
      have hW_ne0 : ∀ j, μs j (W_prev j) ≠ 0 := fun j h0 => by
        have hpos : 0 < γ ^ M := pow_pos hγ0 M
        have := hW_mass j
        rw [h0, ENNReal.toReal_zero] at this
        linarith
      let μ' : Fin n → Measure (Fin (n + 1) → ℝ) :=
        fun j => (μs j (W_prev j))⁻¹ • (μs j).restrict (W_prev j)
      have hμ'_prob : ∀ j, IsProbabilityMeasure (μ' j) := fun j =>
        isProbabilityMeasure_normRestrict (μs j) (hW_ne0 j)
      have hμ'_null : ∀ j, HyperplaneNull (μ' j) := fun j =>
        hyperplaneNull_restrict_smul (hnull j) (W_prev j) _
      let w_last : Fin n → ℝ := pts (Fin.last M)
      let ν : Fin n → Measure (Fin n → ℝ) := fun j => (μ' j).map (shearProj w_last)
      have hν_prob : ∀ j, IsProbabilityMeasure (ν j) := fun j => by
        have := hμ'_prob j
        exact isProbabilityMeasure_map_meas (μ' j) (measurable_shearProj w_last)
      have hν_null : ∀ j, HyperplaneNull (ν j) := fun j =>
        hyperplaneNull_map_shearProj (hμ'_null j) w_last
      obtain ⟨U, s_last, hU_meas, hU_mass, hU_sgn⟩ := ih_dim ν hν_prob hν_null
      let W : Fin n → Set (Fin (n + 1) → ℝ) := fun j => W_prev j ∩ (shearProj w_last) ⁻¹' (U j)
      refine ⟨W, Fin.snoc sgn_prev s_last,
        fun j => (hW_meas j).inter ((hU_meas j).preimage (measurable_shearProj w_last)), ?_, ?_⟩
      · intro j
        have hmeas_pre : MeasurableSet ((shearProj w_last) ⁻¹' (U j)) :=
          (hU_meas j).preimage (measurable_shearProj w_last)
        have hEq : ν j (U j) = (μs j (W_prev j))⁻¹ * μs j (W j) := by
          simp only [ν, μ']
          rw [Measure.map_apply (measurable_shearProj w_last) (hU_meas j),
            smul_apply, smul_eq_mul, Measure.restrict_apply hmeas_pre,
            Set.inter_comm]
        have hEqR : (μs j (W j)).toReal = (μs j (W_prev j)).toReal * (ν j (U j)).toReal := by
          rw [hEq, ENNReal.toReal_mul, ENNReal.toReal_inv]
          have hpos : (μs j (W_prev j)).toReal ≠ 0 := by
            have := hW_mass j; have hp := pow_pos hγ0 M; linarith
          field_simp [hpos]
        rw [hEqR, pow_succ]
        exact mul_le_mul (hW_mass j) (hU_mass j) hγ0.le ENNReal.toReal_nonneg
      · intro t xs hxs
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp only [Fin.snoc_last]
          exact hU_sgn (fun j => shearProj w_last (xs j)) (fun j => (hxs j).2)
        · simp only [Fin.snoc_castSucc]
          exact hW_sgn t' xs (fun j => (hxs j).1)

lemma same_sign_det_lemma_succ (m : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      ∀ (μ : Fin (m + 1) → Measure (Fin (m + 1) → ℝ)),
        (∀ i, IsProbabilityMeasure (μ i)) →
        (∀ i, HyperplaneNull (μ i)) →
        ∃ (Z : Fin (m + 1) → Set (Fin (m + 1) → ℝ)) (s : Bool),
          (∀ i, MeasurableSet (Z i)) ∧
          (∀ i, γ ≤ (μ i (Z i)).toReal) ∧
          ∀ (xs : Fin (m + 1) → (Fin (m + 1) → ℝ)), (∀ i, xs i ∈ Z i) →
            if s then 0 < Matrix.det (Matrix.of xs) else Matrix.det (Matrix.of xs) < 0 := by
  induction m with
  | zero =>
      refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      intro μ hprob hnull
      have := hprob 0
      let P : Set (Fin 1 → ℝ) := {x | 0 < x 0}
      let N : Set (Fin 1 → ℝ) := {x | x 0 < 0}
      let Z0 : Set (Fin 1 → ℝ) := {x | x 0 = 0}
      have hP_m : MeasurableSet P := measurableSet_lt measurable_const (measurable_pi_apply 0)
      have hN_m : MeasurableSet N := measurableSet_lt (measurable_pi_apply 0) measurable_const
      have hZ0 : μ 0 Z0 = 0 := by
        let f : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
        have hf : f ≠ 0 := by
          intro h0
          have := congrArg (fun g : (Fin 1 → ℝ) →ₗ[ℝ] ℝ => g (fun _ => 1)) h0
          simp [f] at this
        exact hnull 0 f 0 hf
      have hunion : P ∪ N ∪ Z0 = Set.univ := by
        ext x; simp only [P, N, Z0, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rcases lt_trichotomy (x 0) 0 with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
      have hsum : (μ 0 P).toReal + (μ 0 N).toReal = 1 := by
        have hdisj : Disjoint P N := Set.disjoint_left.mpr fun x h1 h2 => by
          simp only [P, N, Set.mem_ofPred_eq] at h1 h2; linarith
        have h1 : μ 0 (P ∪ N) = 1 := by
          have hle : μ 0 (P ∪ N) ≤ 1 := by
            rw [← measure_univ (μ := μ 0)]; exact measure_mono (Set.subset_univ _)
          have hge : 1 ≤ μ 0 (P ∪ N) := by
            calc (1 : ℝ≥0∞) = μ 0 Set.univ := measure_univ.symm
              _ = μ 0 (P ∪ N ∪ Z0) := by rw [hunion]
              _ ≤ μ 0 (P ∪ N) + μ 0 Z0 := measure_union_le _ _
              _ = μ 0 (P ∪ N) := by rw [hZ0, add_zero]
          exact le_antisymm hle hge
        rw [measure_union hdisj hN_m] at h1
        have := congrArg ENNReal.toReal h1
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
        exact this
      by_cases hP : (1 : ℝ) / 2 ≤ (μ 0 P).toReal
      · refine ⟨fun _ => P, true, fun _ => hP_m, fun i => by fin_cases i; exact hP, ?_⟩
        intro xs hxs
        have h0 : 0 < xs 0 0 := hxs 0
        simpa [Matrix.det_fin_one] using h0
      · refine ⟨fun _ => N, false, fun _ => hN_m, fun i => by fin_cases i; dsimp; linarith, ?_⟩
        intro xs hxs
        have h0 : xs 0 0 < 0 := hxs 0
        simpa [Matrix.det_fin_one] using h0
  | succ m ih =>
      obtain ⟨γ_n, hγ0, hγ1, ih_dim⟩ := ih
      let n : ℕ := m + 1
      let δ : ℝ := γ_n ^ (n * 2 ^ n) / 2
      have hδ : 0 < δ := by positivity
      let r : ℕ := Nat.ceil (4 * (defBound n : ℝ) / δ) + 1
      let γ_next : ℝ := min (1 / (8 * (rangeBound n r : ℝ))) (γ_n ^ (2 ^ n))
      have hT_pos : (0 : ℝ) < (rangeBound n r : ℝ) := Nat.cast_pos.mpr (rangeBound_pos n r)
      have hγ_next0 : 0 < γ_next := lt_min (by positivity) (pow_pos hγ0 _)
      have hγ_next1 : γ_next ≤ 1 := (min_le_right _ _).trans (pow_le_one₀ hγ0.le hγ1)
      refine ⟨γ_next, hγ_next0, hγ_next1, ?_⟩
      intro μ hprob hnull
      have hsf_succ : ∀ j : Fin n, SigmaFinite (μ j.succ) := fun j => by
        have := hprob j.succ; infer_instance
      -- Step 1: Split μ 0 on x (Fin.last n) > 0 vs < 0
      let Hpos : Set (Fin (n + 1) → ℝ) := {x | 0 < x (Fin.last n)}
      let Hneg : Set (Fin (n + 1) → ℝ) := {x | x (Fin.last n) < 0}
      let Hzero : Set (Fin (n + 1) → ℝ) := {x | x (Fin.last n) = 0}
      have hHzero : μ 0 Hzero = 0 := by
        let f : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Fin.last n)
        have hf : f ≠ 0 := by
          intro h0
          have := congrArg (fun g : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ => g (fun _ => 1)) h0
          simp [f] at this
        exact hnull 0 f 0 hf
      have hHpos_m : MeasurableSet Hpos :=
        measurableSet_lt measurable_const (measurable_pi_apply (Fin.last n))
      have hHneg_m : MeasurableSet Hneg :=
        measurableSet_lt (measurable_pi_apply (Fin.last n)) measurable_const
      have hsumH : (μ 0 Hpos).toReal + (μ 0 Hneg).toReal = 1 := by
        have hdisj : Disjoint Hpos Hneg := Set.disjoint_left.mpr fun x h1 h2 => by
          simp only [Hpos, Hneg, Set.mem_ofPred_eq] at h1 h2; linarith
        have hunion : Hpos ∪ Hneg ∪ Hzero = Set.univ := by
          ext x; simp only [Hpos, Hneg, Hzero, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          rcases lt_trichotomy (x (Fin.last n)) 0 with h | h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
          · exact Or.inl (Or.inl h)
        have h1 : μ 0 (Hpos ∪ Hneg) = 1 := by
          refine le_antisymm (by rw [← measure_univ (μ := μ 0)]; exact measure_mono (Set.subset_univ _)) ?_
          calc (1 : ℝ≥0∞) = μ 0 Set.univ := measure_univ.symm
            _ = μ 0 (Hpos ∪ Hneg ∪ Hzero) := by rw [hunion]
            _ ≤ μ 0 (Hpos ∪ Hneg) + μ 0 Hzero := measure_union_le _ _
            _ = μ 0 (Hpos ∪ Hneg) := by rw [hHzero, add_zero]
        rw [measure_union hdisj hHneg_m] at h1
        have := congrArg ENNReal.toReal h1
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
        exact this
      have hex_sign : ∃ s0 : Bool,
          let Hs : Set (Fin (n + 1) → ℝ) := if s0 then Hpos else Hneg
          MeasurableSet Hs ∧ (1 : ℝ) / 2 ≤ (μ 0 Hs).toReal := by
        by_cases h : (1 : ℝ) / 2 ≤ (μ 0 Hpos).toReal
        · exact ⟨true, hHpos_m, h⟩
        · exact ⟨false, hHneg_m, by dsimp; linarith⟩
      rcases hex_sign with ⟨s0, hHs_meas, hHs_mass⟩
      let Hs : Set (Fin (n + 1) → ℝ) := if s0 then Hpos else Hneg
      have hHs_ne0 : ∀ x ∈ Hs, x (Fin.last n) ≠ 0 := by
        intro x hx; cases s0
        · simp only [Hs, Bool.false_eq_true, ↓reduceIte, Hneg, Set.mem_ofPred_eq] at hx; linarith
        · simp only [Hs, ↓reduceIte, Hpos, Set.mem_ofPred_eq] at hx; linarith
      -- Step 2: Radial projection ρ : x ↦ (x_0 / x_n, ..., x_{n-1} / x_n)
      let ρ : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun x j => x j.castSucc / x (Fin.last n)
      have hρ_meas : Measurable ρ :=
        measurable_pi_iff.mpr fun j =>
          (measurable_pi_apply j.castSucc).div (measurable_pi_apply (Fin.last n))
      let μ_proj : Measure (Fin n → ℝ) := ((μ 0).restrict Hs).map ρ
      have hμ_proj_fin : IsFiniteMeasure μ_proj := by
        constructor
        rw [Measure.map_apply hρ_meas MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
        exact measure_lt_top (μ 0) Hs
      have hμ_proj_null : HyperplaneNull μ_proj := by
        intro f c hf
        have hfm : MeasurableSet {u : Fin n → ℝ | f u = c} :=
          (isClosed_eq f.continuous_of_finiteDimensional continuous_const).measurableSet
        rw [Measure.map_apply hρ_meas hfm, Measure.restrict_apply (hfm.preimage hρ_meas)]
        let g : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun x => f (Fin.init x) - c * x (Fin.last n)
            map_add' := fun x y => by
              have hinit : Fin.init (x + y) = Fin.init x + Fin.init y := by ext j; rfl
              rw [hinit, map_add]; simp only [Pi.add_apply]; ring
            map_smul' := fun a x => by
              have hinit : Fin.init (a • x) = a • Fin.init x := by ext j; rfl
              rw [hinit, map_smul]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
        have hg_ne : g ≠ 0 := by
          intro h0; apply hf; refine LinearMap.ext fun y => ?_
          have := congrArg (fun φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ => φ (Fin.snoc (α := fun _ => ℝ) y 0)) h0
          have hinit_snoc : Fin.init (Fin.snoc (α := fun _ => ℝ) y 0) = y := by ext j; simp [Fin.init_def]
          simpa [g, hinit_snoc] using this
        have hsub : ρ ⁻¹' {u | f u = c} ∩ Hs ⊆ {x | g x = 0} := by
          rintro x ⟨hfx, hxHs⟩
          have hx0 := hHs_ne0 x hxHs
          have hρ_eq : ρ x = (x (Fin.last n))⁻¹ • Fin.init x := by
            ext j; simp [ρ, Fin.init_def, div_eq_inv_mul]
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, hρ_eq, map_smul, smul_eq_mul] at hfx
          simp only [Set.mem_ofPred_eq, g, LinearMap.coe_mk, AddHom.coe_mk]
          have h1 := congrArg (fun t => x (Fin.last n) * t) hfx
          rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul] at h1
          linarith
        exact measure_mono_null hsub (hnull 0 g 0 hg_ne)
      -- Step 3: Pick R : ℕ such that (μ_proj (openBox n R)).toReal ≥ 1 / 4
      have hex_R : ∃ k : ℕ, (1 : ℝ) / 4 ≤ (μ_proj (openBox n ((k + 1 : ℕ) : ℝ))).toReal := by
        let B : ℕ → Set (Fin n → ℝ) := fun k => openBox n ((k + 1 : ℕ) : ℝ)
        have hmono : Monotone B := fun a b hab u hu j => by
          have hab' : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hab 1
          exact ⟨by linarith [(hu j).1], by linarith [(hu j).2]⟩
        have hunion : (⋃ k : ℕ, B k) = Set.univ := by
          ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, openBox, Set.mem_ofPred_eq]
          let M := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n => |u j|)
          refine ⟨Nat.ceil M, fun j => ?_⟩
          have hj : |u j| ≤ M := Finset.le_sup' (fun j : Fin n => |u j|) (Finset.mem_univ j)
          have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
          have hlt : |u j| < ((Nat.ceil M + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact abs_lt.mp hlt
        have htend := tendsto_measure_iUnion_atTop (μ := μ_proj) hmono
        rw [hunion] at htend
        have huniv_mass : (1 : ℝ) / 2 ≤ (μ_proj Set.univ).toReal := by
          have hEq : μ_proj Set.univ = μ 0 Hs := by
            rw [Measure.map_apply hρ_meas MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
          rw [hEq]; exact hHs_mass
        have hlt_enn : ENNReal.ofReal (1 / 4) < μ_proj Set.univ := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ_proj Set.univ)]
          exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
        have hev := (tendsto_order.mp htend).1 (ENNReal.ofReal (1 / 4)) hlt_enn
        rcases Filter.eventually_atTop.mp hev with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hle := (hk k le_rfl).le
        have hR := ENNReal.toReal_mono (measure_ne_top μ_proj _) hle
        rw [ENNReal.toReal_ofReal (by norm_num)] at hR
        exact hR
      rcases hex_R with ⟨kR, hR_mass⟩
      let R : ℝ := ((kR + 1 : ℕ) : ℝ)
      have hbox_ne0 : μ_proj (openBox n R) ≠ 0 := fun h0 => by
        rw [h0, ENNReal.toReal_zero] at hR_mass; norm_num at hR_mass
      -- Step 4: Normalize μ_proj on openBox n R to probability measure mu1
      let mu1 : Measure (Fin n → ℝ) := (μ_proj (openBox n R))⁻¹ • μ_proj.restrict (openBox n R)
      have hmu1_prob : IsProbabilityMeasure mu1 :=
        isProbabilityMeasure_normRestrict μ_proj hbox_ne0
      have hmu1_supp : mu1 (openBox n R) = 1 := by
        simp only [mu1, smul_apply, smul_eq_mul, Measure.restrict_apply_self]
        exact ENNReal.inv_mul_cancel hbox_ne0 (measure_ne_top μ_proj _)
      have hmu1_null : HyperplaneNull mu1 :=
        hyperplaneNull_restrict_smul hμ_proj_null (openBox n R) _
      -- Step 5: Push Measure.pi (fun j => μ j.succ) forward by detAff to ν
      let μ_prod : Measure (Fin n → (Fin (n + 1) → ℝ)) := Measure.pi (fun j : Fin n => μ j.succ)
      have hμ_prod_prob : IsProbabilityMeasure μ_prod := by
        constructor
        have hpi := pi_pi_prob (fun j : Fin n => μ j.succ) (fun j => hprob j.succ)
          (fun _ : Fin n => (Set.univ : Set (Fin (n + 1) → ℝ)))
        have huniv : (Set.univ.pi fun _ : Fin n => (Set.univ : Set (Fin (n + 1) → ℝ))) = Set.univ := by
          ext _; simp
        rw [huniv] at hpi
        rw [hpi]
        refine Finset.prod_eq_one fun j _ => by have := hprob j.succ; exact measure_univ
      let ν : Measure (AffFun n) := μ_prod.map detAff
      have hν_prob : IsProbabilityMeasure ν :=
        isProbabilityMeasure_map_meas μ_prod measurable_detAff
      -- Step 6: Call clarkson_good_cell!
      obtain ⟨V₀, C, hC_meas, hC_hull, hC_mass, hV₀_conf⟩ :=
        clarkson_good_cell mu1 hmu1_supp hmu1_null ν hδ
      -- Step 7: Pull C back to Z₀ ⊆ Hs
      let Z₀ : Set (Fin (n + 1) → ℝ) := Hs ∩ ρ ⁻¹' (C ∩ openBox n R)
      have hZ₀_meas : MeasurableSet Z₀ :=
        hHs_meas.inter ((hC_meas.inter (measurableSet_openBox n R)).preimage hρ_meas)
      have hZ₀_mass : 1 / (8 * (rangeBound n r : ℝ)) ≤ (μ 0 Z₀).toReal := by
        have hEq1 : μ 0 Z₀ = μ_proj (C ∩ openBox n R) := by
          rw [Measure.map_apply hρ_meas (hC_meas.inter (measurableSet_openBox n R)),
            Measure.restrict_apply ((hC_meas.inter (measurableSet_openBox n R)).preimage hρ_meas),
            Set.inter_comm]
        have hEq2 : mu1 C = (μ_proj (openBox n R))⁻¹ * μ_proj (C ∩ openBox n R) := by
          simp only [mu1, smul_apply, smul_eq_mul, Measure.restrict_apply hC_meas]
        have hEqR : (μ 0 Z₀).toReal = (μ_proj (openBox n R)).toReal * (mu1 C).toReal := by
          rw [hEq1, hEq2, ENNReal.toReal_mul, ENNReal.toReal_inv]
          have hpos : (μ_proj (openBox n R)).toReal ≠ 0 := by linarith
          field_simp [hpos]
        rw [hEqR]
        calc 1 / (8 * (rangeBound n r : ℝ))
            = (1 / 4) * (1 / (2 * (rangeBound n r : ℝ))) := by ring
          _ ≤ (μ_proj (openBox n R)).toReal * (mu1 C).toReal :=
              mul_le_mul hR_mass hC_mass (by positivity) ENNReal.toReal_nonneg
      -- Step 8: Iterate n-dim IH over all 2^n vertices V₀ k via shear projections
      obtain ⟨W, sgn, hW_meas, hW_mass, hW_sgn⟩ :=
        iter_same_sign_shear hγ0 hγ1 ih_dim (fun j => μ j.succ) (fun j => hprob j.succ)
          (fun j => hnull j.succ) (2 ^ n) V₀
      -- Combine with (-1)^n factor in det_shear_eq
      let sgn' : Fin (2 ^ n) → Bool := fun k => if Even n then sgn k else !(sgn k)
      have hW_eval : ∀ (k : Fin (2 ^ n)) (xs : Fin n → (Fin (n + 1) → ℝ)), (∀ j, xs j ∈ W j) →
          if sgn' k then 0 < evalAff (detAff xs) (V₀ k) else evalAff (detAff xs) (V₀ k) < 0 := by
        intro k xs hxs
        rw [evalAff_detAff, det_shear_eq]
        have hsh := hW_sgn k xs hxs
        by_cases hev : Even n
        · have hpow : (-1 : ℝ) ^ n = 1 := Even.neg_one_pow hev
          simp only [sgn', ite_eq_left hev, hpow, one_mul]
          exact hsh
        · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
          have hpow : (-1 : ℝ) ^ n = -1 := Odd.neg_one_pow hodd
          simp only [sgn', ite_eq_right hev, hpow, neg_one_mul]
          cases hsk : sgn k <;> simp only [hsk, Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte] at hsh ⊢ <;> linarith
      -- Step 9: Show all sgn' k are equal using (μ_prod (univ.pi W)).toReal ≥ 2 * δ > δ
      have hall_eq : ∀ k : Fin (2 ^ n), sgn' k = sgn' 0 := by
        let P : Set (Fin n → (Fin (n + 1) → ℝ)) := Set.univ.pi W
        have hP_mass : 2 * δ ≤ (μ_prod P).toReal := by
          have hpi : μ_prod P = ∏ j : Fin n, μ j.succ (W j) :=
            pi_pi_prob (fun j : Fin n => μ j.succ) (fun j => hprob j.succ) W
          rw [hpi, ENNReal.toReal_prod]
          have hprod_ge : (γ_n ^ (2 ^ n)) ^ n ≤ ∏ j : Fin n, (μ j.succ (W j)).toReal := by
            calc (γ_n ^ (2 ^ n)) ^ n = ∏ _j : Fin n, γ_n ^ (2 ^ n) := by simp
              _ ≤ ∏ j : Fin n, (μ j.succ (W j)).toReal :=
                  Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hγ0.le _) (fun j _ => hW_mass j)
          have hpow_eq : (γ_n ^ (2 ^ n)) ^ n = 2 * δ := by
            simp only [δ, ← pow_mul, mul_comm]; ring
          linarith
        have hsp_meas : MeasurableSet {h : AffFun n | Splits h V₀} := by
          have hEq : {h : AffFun n | Splits h V₀} =
              (⋃ k₁ : Fin (2 ^ n), {h | evalAff h (V₀ k₁) < 0}) ∩
              (⋃ k₂ : Fin (2 ^ n), {h | 0 < evalAff h (V₀ k₂)}) := by ext h; simp [Splits]
          rw [hEq]
          exact (MeasurableSet.iUnion fun k =>
              measurableSet_lt (measurable_evalAff.comp (measurable_id.prodMk measurable_const)) measurable_const).inter
            (MeasurableSet.iUnion fun k =>
              measurableSet_lt measurable_const (measurable_evalAff.comp (measurable_id.prodMk measurable_const)))
        have hex_nosp : ∃ xs ∈ P, ¬ Splits (detAff xs) V₀ := by
          by_contra hall_sp; push Not at hall_sp
          have hsub : P ⊆ detAff ⁻¹' {h : AffFun n | Splits h V₀} := fun xs hxs => hall_sp xs hxs
          have hle : μ_prod P ≤ ν {h : AffFun n | Splits h V₀} := by
            rw [Measure.map_apply measurable_detAff hsp_meas]
            exact measure_mono hsub
          have hleR := ENNReal.toReal_mono (measure_ne_top ν _) hle
          linarith
        rcases hex_nosp with ⟨xs_star, hxs_star, hnosp⟩
        intro k
        by_contra hne
        have hxs_mem : ∀ j, xs_star j ∈ W j := fun j => hxs_star j (Set.mem_univ j)
        have h1 := hW_eval k xs_star hxs_mem
        have h2 := hW_eval 0 xs_star hxs_mem
        apply hnosp
        cases hk : sgn' k <;> cases h0 : sgn' 0
        · exact (hne (hk.trans h0.symm)).elim
        · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h1
          simp only [h0, ↓reduceIte] at h2
          exact ⟨⟨k, h1⟩, ⟨0, h2⟩⟩
        · simp only [hk, ↓reduceIte] at h1
          simp only [h0, Bool.false_eq_true, ↓reduceIte] at h2
          exact ⟨⟨0, h2⟩, ⟨k, h1⟩⟩
        · exact (hne (hk.trans h0.symm)).elim
      -- Step 10: Assemble Z = Fin.cons Z₀ W and final sign s_final
      let s_final : Bool := if s0 then sgn' 0 else !(sgn' 0)
      refine ⟨Fin.cons Z₀ W, s_final, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases hZ₀_meas hW_meas i
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]; exact (min_le_left _ _).trans hZ₀_mass
        · simp only [Fin.cons_succ]; exact (min_le_right _ _).trans (hW_mass j)
      · intro xs hxs
        have hx0 : xs 0 ∈ Z₀ := hxs 0
        have hxs' : ∀ j : Fin n, xs j.succ ∈ W j := fun j => hxs j.succ
        have hcons : xs = Fin.cons (xs 0) (fun j : Fin n => xs j.succ) := by
          ext i; refine Fin.cases rfl (fun j => rfl) i
        rw [hcons, det_cons_eq_last_mul_evalAff (xs 0) (hHs_ne0 (xs 0) hx0.1)]
        have hρ_hull : ρ (xs 0) ∈ convexHull ℝ (Set.range V₀) := hC_hull _ hx0.2.1
        have hlast_sgn : if s0 then 0 < xs 0 (Fin.last n) else xs 0 (Fin.last n) < 0 := by
          have hxHs := hx0.1
          cases s0 <;> simpa [Hs, Hpos, Hneg] using hxHs
        cases h0 : sgn' 0
        · have hev_neg : evalAff (detAff (fun j => xs j.succ)) (ρ (xs 0)) < 0 := by
            refine evalAff_neg_of_mem_convexHull _ V₀ hρ_hull fun k => ?_
            have hk := hW_eval k (fun j => xs j.succ) hxs'
            rw [hall_eq k, h0] at hk
            exact hk
          cases hs0 : s0 <;> simp only [s_final, hs0, h0, Bool.not_false, Bool.false_eq_true,
            ↓reduceIte] at hlast_sgn ⊢
          · exact mul_pos_of_neg_of_neg hlast_sgn hev_neg
          · exact mul_neg_of_pos_of_neg hlast_sgn hev_neg
        · have hev_pos : 0 < evalAff (detAff (fun j => xs j.succ)) (ρ (xs 0)) := by
            refine evalAff_pos_of_mem_convexHull _ V₀ hρ_hull fun k => ?_
            have hk := hW_eval k (fun j => xs j.succ) hxs'
            rw [hall_eq k, h0] at hk
            exact hk
          cases hs0 : s0 <;> simp only [s_final, hs0, h0, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte] at hlast_sgn ⊢
          · exact mul_neg_of_neg_of_pos hlast_sgn hev_pos
          · exact mul_pos hlast_sgn hev_pos

/-! Part 5: Lemma 7.4 (`claim_25`) and Theorem 1.8 (`claim_10` from `claim_17`) -/

lemma hyperplaneNull_map_sub {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (hnull : HyperplaneNull μ) (q : Fin d → ℝ) :
    HyperplaneNull (μ.map (fun x => x - q)) := by
  intro f c hf
  have hsub_meas : Measurable (fun x : Fin d → ℝ => x - q) :=
    (continuous_id.sub continuous_const).measurable
  have hmeas : MeasurableSet {y : Fin d → ℝ | f y = c} :=
    (isClosed_eq f.continuous_of_finiteDimensional continuous_const).measurableSet
  rw [Measure.map_apply hsub_meas hmeas]
  have hEq : (fun x : Fin d → ℝ => x - q) ⁻¹' {y | f y = c} = {x | f x = c + f q} := by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_sub]
    constructor <;> intro h <;> linarith
  rw [hEq]
  exact hnull f (c + f q) hf

theorem prove_claim_25 : claim_25 := by
  intro d hd
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨m, rfl⟩
  obtain ⟨γ, hγ0, hγ1, hdet⟩ := same_sign_det_lemma_succ m
  refine ⟨γ ^ (m + 2), pow_pos hγ0 _, ?_⟩
  intro μ hfin hnull S hS_meas q
  have hsub_meas : Measurable (fun x : Fin (m + 1) → ℝ => x - q) :=
    (continuous_id.sub continuous_const).measurable
  -- Handle degenerate case where some S i₀ has measure 0
  by_cases hzero : ∃ i₀ : Fin (m + 2), μ (S i₀) = 0
  · rcases hzero with ⟨i₀, hi₀⟩
    let Y : Fin (m + 2) → Set (Fin (m + 1) → ℝ) := fun i => if i = i₀ then ∅ else S i
    refine ⟨Y, fun i => by unfold Y; split_ifs; exact MeasurableSet.empty; exact hS_meas i,
      fun i => by unfold Y; split_ifs; exact Set.empty_subset _; exact Set.Subset.rfl, ?_, ?_⟩
    · intro i; unfold Y; split_ifs with hi
      · rw [hi, hi₀, ENNReal.toReal_zero, mul_zero, measure_empty, ENNReal.toReal_zero]
      · have hle1 : γ ^ (m + 2) ≤ 1 := pow_le_one₀ hγ0.le hγ1
        nlinarith [ENNReal.toReal_nonneg (a := μ (S i))]
    · refine Or.inr fun v hv => ?_
      have hmem := hv i₀
      simp [Y] at hmem
  · push Not at hzero
    -- Iterate same_sign_det_lemma_succ over M = 0, ..., m + 2
    have hiter : ∀ (M : ℕ), M ≤ m + 2 →
        ∃ (Y : Fin (m + 2) → Set (Fin (m + 1) → ℝ)) (sgn : Fin M → Bool),
          (∀ i, MeasurableSet (Y i)) ∧
          (∀ i, Y i ⊆ S i) ∧
          (∀ i, γ ^ M * (μ (S i)).toReal ≤ (μ (Y i)).toReal) ∧
          ∀ (k : Fin (m + 2)) (hk : k.1 < M) (v : Fin (m + 2) → (Fin (m + 1) → ℝ)),
            (∀ i, v i ∈ Y i) →
            if sgn ⟨k.1, hk⟩ then 0 < Matrix.det (Matrix.of fun j : Fin (m + 1) => v (k.succAbove j) - q)
            else Matrix.det (Matrix.of fun j : Fin (m + 1) => v (k.succAbove j) - q) < 0 := by
      intro M
      induction M with
      | zero =>
        intro _
        exact ⟨S, Fin.elim0, hS_meas, fun _ => Set.Subset.rfl, fun i => by simp,
          fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
      | succ M ih =>
        intro hM
        obtain ⟨Y_prev, sgn_prev, hY_meas, hY_sub, hY_mass, hY_sgn⟩ := ih (by omega)
        let k₀ : Fin (m + 2) := ⟨M, by omega⟩
        have hY_ne0 : ∀ i, μ (Y_prev i) ≠ 0 := fun i h0 => by
          have hS_pos : 0 < (μ (S i)).toReal :=
            ENNReal.toReal_pos (hzero i) (measure_ne_top μ (S i))
          have h1 := hY_mass i
          rw [h0, ENNReal.toReal_zero] at h1
          have h2 : 0 < γ ^ M * (μ (S i)).toReal := mul_pos (pow_pos hγ0 M) hS_pos
          linarith
        let ν : Fin (m + 1) → Measure (Fin (m + 1) → ℝ) := fun j =>
          ((μ (Y_prev (k₀.succAbove j)))⁻¹ • μ.restrict (Y_prev (k₀.succAbove j))).map (fun x => x - q)
        have hν_prob : ∀ j, IsProbabilityMeasure (ν j) := fun j => by
          have := isProbabilityMeasure_normRestrict μ (hY_ne0 (k₀.succAbove j))
          exact isProbabilityMeasure_map_meas _ hsub_meas
        have hν_null : ∀ j, HyperplaneNull (ν j) := fun j =>
          hyperplaneNull_map_sub (hyperplaneNull_restrict_smul hnull _ _) q
        obtain ⟨U, s₀, hU_meas, hU_mass, hU_sgn⟩ := hdet ν hν_prob hν_null
        let Y : Fin (m + 2) → Set (Fin (m + 1) → ℝ) := fun i =>
          if hi : i = k₀ then Y_prev k₀
          else Y_prev i ∩ (fun x => x - q) ⁻¹' (U (Fin.exists_succAbove_eq hi).choose)
        refine ⟨Y, Fin.snoc sgn_prev s₀, ?_, ?_, ?_, ?_⟩
        · intro i; unfold Y; split_ifs with hi
          · exact hY_meas k₀
          · exact (hY_meas i).inter ((hU_meas _).preimage hsub_meas)
        · intro i; unfold Y; split_ifs with hi
          · rw [hi]; exact hY_sub k₀
          · exact Set.inter_subset_left.trans (hY_sub i)
        · intro i; unfold Y; split_ifs with hi
          · rw [hi, pow_succ]
            have h1 := hY_mass k₀
            have hnn : 0 ≤ γ ^ M * (μ (S k₀)).toReal :=
              mul_nonneg (pow_nonneg hγ0.le M) ENNReal.toReal_nonneg
            nlinarith
          · set j := (Fin.exists_succAbove_eq hi).choose
            have hj_eq : k₀.succAbove j = i := (Fin.exists_succAbove_eq hi).choose_spec
            have hmeas_pre : MeasurableSet ((fun x : Fin (m + 1) → ℝ => x - q) ⁻¹' (U j)) :=
              (hU_meas j).preimage hsub_meas
            have hEq : ν j (U j) = (μ (Y_prev i))⁻¹ * μ (Y_prev i ∩ (fun x => x - q) ⁻¹' (U j)) := by
              simp only [ν, hj_eq]
              rw [Measure.map_apply hsub_meas (hU_meas j),
                smul_apply, smul_eq_mul, Measure.restrict_apply hmeas_pre, Set.inter_comm]
            have hEqR : (μ (Y_prev i ∩ (fun x => x - q) ⁻¹' (U j))).toReal =
                (μ (Y_prev i)).toReal * (ν j (U j)).toReal := by
              rw [hEq, ENNReal.toReal_mul, ENNReal.toReal_inv]
              have hpos : (μ (Y_prev i)).toReal ≠ 0 :=
                (ENNReal.toReal_pos (hY_ne0 i) (measure_ne_top μ _)).ne'
              field_simp [hpos]
            rw [hEqR, pow_succ]
            calc γ ^ M * γ * (μ (S i)).toReal
                = (γ ^ M * (μ (S i)).toReal) * γ := by ring
              _ ≤ (μ (Y_prev i)).toReal * (ν j (U j)).toReal :=
                  mul_le_mul (hY_mass i) (hU_mass j) hγ0.le ENNReal.toReal_nonneg
        · intro k hk v hv
          have hv_prev : ∀ i, v i ∈ Y_prev i := fun i => by
            have hvi := hv i; unfold Y at hvi; split_ifs at hvi with hi
            · rwa [← hi] at hvi
            · exact hvi.1
          by_cases hlt : k.1 < M
          · have heq_idx : (⟨k.1, hk⟩ : Fin (M + 1)) = (⟨k.1, hlt⟩ : Fin M).castSucc := rfl
            rw [heq_idx, Fin.snoc_castSucc]
            exact hY_sgn k hlt v hv_prev
          · have hkM : k.1 = M := by omega
            have hkk₀ : k = k₀ := Fin.ext hkM
            have heq_idx : (⟨k.1, hk⟩ : Fin (M + 1)) = Fin.last M := Fin.ext hkM
            rw [heq_idx, Fin.snoc_last, hkk₀]
            refine hU_sgn (fun j => v (k₀.succAbove j) - q) fun j => ?_
            have hne : k₀.succAbove j ≠ k₀ := Fin.succAbove_ne k₀ j
            have hmem := hv (k₀.succAbove j)
            simp only [Y, dite_eq_right hne] at hmem
            have hj_eq : (Fin.exists_succAbove_eq hne).choose = j :=
              Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec
            rw [hj_eq] at hmem
            exact hmem.2
    obtain ⟨Y, sgn, hY_meas, hY_sub, hY_mass, hY_sgn⟩ := hiter (m + 2) le_rfl
    -- Convert matrix det signs to Cramer coefficient signs D(v - q) k
    let sgnC : Fin (m + 2) → Bool := fun k => if Even k.1 then sgn k else !(sgn k)
    have hY_cramer : ∀ (k : Fin (m + 2)) (v : Fin (m + 2) → (Fin (m + 1) → ℝ)),
        (∀ i, v i ∈ Y i) →
        if sgnC k then 0 < cramerCoeff (fun i => v i - q) k
        else cramerCoeff (fun i => v i - q) k < 0 := by
      intro k v hv
      have hdet_s := hY_sgn k k.2 v hv
      unfold cramerCoeff
      by_cases hev : Even k.1
      · have hpow : (-1 : ℝ) ^ (k : ℕ) = 1 := Even.neg_one_pow hev
        simp only [sgnC, ite_eq_left hev, hpow, one_mul]
        exact hdet_s
      · have hodd : Odd k.1 := Nat.not_even_iff_odd.mp hev
        have hpow : (-1 : ℝ) ^ (k : ℕ) = -1 := Odd.neg_one_pow hodd
        simp only [sgnC, ite_eq_right hev, hpow, neg_one_mul]
        cases hsk : sgn k <;> simp only [hsk, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hdet_s ⊢ <;> linarith
    refine ⟨Y, hY_meas, hY_sub, hY_mass, ?_⟩
    by_cases hall : ∀ k : Fin (m + 2), sgnC k = sgnC 0
    · refine Or.inl fun v hv => ?_
      rw [mem_convexHull_translate_iff]
      refine mem_convexHull_zero_of_same_sign_cramer _ ?_
      cases h0 : sgnC 0
      · refine Or.inr fun k => ?_
        have hk := hY_cramer k v hv
        rw [hall k, h0] at hk
        exact hk
      · refine Or.inl fun k => ?_
        have hk := hY_cramer k v hv
        rw [hall k, h0] at hk
        exact hk
    · push Not at hall
      rcases hall with ⟨k_diff, hk_diff⟩
      refine Or.inr fun v hv => ?_
      rw [mem_convexHull_translate_iff]
      have h0_ne : cramerCoeff (fun i => v i - q) 0 ≠ 0 := by
        have h0 := hY_cramer 0 v hv
        cases h : sgnC 0 <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at h0 <;> linarith
      refine not_mem_convexHull_zero_of_mixed_sign_cramer _ h0_ne ?_
      have h0 := hY_cramer 0 v hv
      have hk := hY_cramer k_diff v hv
      cases h0b : sgnC 0 <;> cases hkb : sgnC k_diff
      · exact (hk_diff (hkb.trans h0b.symm)).elim
      · simp only [h0b, Bool.false_eq_true, ↓reduceIte] at h0
        simp only [hkb, ↓reduceIte] at hk
        exact ⟨⟨k_diff, hk⟩, ⟨0, h0⟩⟩
      · simp only [h0b, ↓reduceIte] at h0
        simp only [hkb, Bool.false_eq_true, ↓reduceIte] at hk
        exact ⟨⟨0, h0⟩, ⟨k_diff, hk⟩⟩
      · exact (hk_diff (hkb.trans h0b.symm)).elim

/-- Theorem 1.8. -/
def claim_10 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (ε : ℝ), 0 < ε →
    ∃ K : ℕ, d + 1 ≤ K ∧
      ∀ (k : ℕ), K ≤ k →
        ∀ (q : Fin d → ℝ) (μ : Measure (Fin d → ℝ)),
          IsFiniteMeasure μ → HyperplaneNull μ →
          ∃ A : Fin k → Set (Fin d → ℝ),
            (∀ i, MeasurableSet (A i)) ∧
            Pairwise (Function.onFun Disjoint A) ∧
            (⋃ i, A i) = Set.univ ∧
            (∀ i, (μ (A i)).toReal = (μ Set.univ).toReal / (k : ℝ)) ∧
            ((((Finset.univ : Finset (Fin k)).powersetCard (d + 1)).filter
              (fun I => ¬ IsHomogeneousSub q A I)).card : ℝ) ≤
              ε * (k.choose (d + 1) : ℝ)

lemma hyperplaneNull_noAtoms {d : ℕ} (hd : 1 ≤ d) {μ : Measure (Fin d → ℝ)}
    [IsFiniteMeasure μ] (hnull : HyperplaneNull μ) : NoAtoms μ := by
  rw [noAtoms_iff_forall_exists]
  intro s hs hμs
  by_contra hno
  push Not at hno
  have hdich : ∀ A : Set (Fin d → ℝ), MeasurableSet A →
      μ (s ∩ A) = 0 ∨ μ (s ∩ Aᶜ) = 0 := by
    intro A hA
    by_cases h0 : μ (s ∩ A) = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < μ (s ∩ A) := pos_iff_ne_zero.mpr h0
      have hge := hno (s ∩ A) Set.inter_subset_left (hs.inter hA) hpos
      have heq : μ (s ∩ A) = μ s := le_antisymm (measure_mono Set.inter_subset_left) hge
      have hadd := measure_inter_add_sdiff (μ := μ) s hA
      have hdiff : s \ A = s ∩ Aᶜ := rfl
      rw [hdiff, heq] at hadd
      have hinj := ENNReal.add_right_inj (measure_ne_top μ s) (b := μ (s ∩ Aᶜ)) (c := 0)
      rw [add_zero] at hinj
      exact hinj.mp hadd
  let i₀ : Fin d := ⟨0, by omega⟩
  let E : Set ℝ := {r : ℝ | μ (s ∩ {x : Fin d → ℝ | x i₀ ≤ r}) = 0}
  have hle_m : ∀ r : ℝ, MeasurableSet {x : Fin d → ℝ | x i₀ ≤ r} := fun r =>
    measurableSet_le (measurable_pi_apply i₀) measurable_const
  have hcompl_eq : ∀ r : ℝ, {x : Fin d → ℝ | x i₀ ≤ r}ᶜ = {x : Fin d → ℝ | r < x i₀} := by
    intro r; ext x; simp [not_le]
  have hE_ne : E.Nonempty := by
    let B : ℕ → Set (Fin d → ℝ) := fun n => s ∩ {x | -(n : ℝ) < x i₀}
    have hmono : Monotone B := fun a b hab x hx => by
      have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      have hx2 : -(a : ℝ) < x i₀ := hx.2
      exact ⟨hx.1, by change -(b : ℝ) < x i₀; linarith⟩
    have hunion : (⋃ n : ℕ, B n) = s := by
      ext x; simp only [Set.mem_iUnion, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx; refine ⟨Nat.floor (-x i₀) + 1, hx, ?_⟩
        have := Nat.lt_floor_add_one (-x i₀); push_cast; linarith
    have htend := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hunion] at htend
    have hev := (tendsto_order.mp htend).1 0 hμs
    rcases Filter.eventually_atTop.mp hev with ⟨n, hn⟩
    have hpos : 0 < μ (s ∩ {x | -(n : ℝ) < x i₀}) := hn n le_rfl
    have h0 := (hdich {x | x i₀ ≤ -(n : ℝ)} (hle_m _)).resolve_right (by
      rw [hcompl_eq]; exact hpos.ne')
    exact ⟨-(n : ℝ), h0⟩
  have hE_bdd : BddAbove E := by
    let B : ℕ → Set (Fin d → ℝ) := fun n => s ∩ {x | x i₀ ≤ (n : ℝ)}
    have hmono : Monotone B := fun a b hab x hx => by
      have hx2 : x i₀ ≤ (a : ℝ) := hx.2
      exact ⟨hx.1, hx2.trans (Nat.cast_le.mpr hab)⟩
    have hunion : (⋃ n : ℕ, B n) = s := by
      ext x; simp only [Set.mem_iUnion, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx; exact ⟨Nat.ceil (x i₀), hx, Nat.le_ceil (x i₀)⟩
    have htend := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hunion] at htend
    have hev := (tendsto_order.mp htend).1 0 hμs
    rcases Filter.eventually_atTop.mp hev with ⟨m, hm⟩
    have hpos : 0 < μ (s ∩ {x | x i₀ ≤ (m : ℝ)}) := hm m le_rfl
    refine ⟨(m : ℝ), fun r hr => ?_⟩
    by_contra hgt; push Not at hgt
    have hsub : s ∩ {x | x i₀ ≤ (m : ℝ)} ⊆ s ∩ {x | x i₀ ≤ r} :=
      fun x hx => ⟨hx.1, hx.2.trans hgt.le⟩
    have h0 : μ (s ∩ {x | x i₀ ≤ (m : ℝ)}) = 0 := measure_mono_null hsub hr
    exact hpos.ne' h0
  let c : ℝ := sSup E
  have hlt_zero : μ (s ∩ {x | x i₀ < c}) = 0 := by
    have hEq : s ∩ {x : Fin d → ℝ | x i₀ < c} =
        ⋃ n : ℕ, s ∩ {x | x i₀ ≤ c - 1 / ((n : ℝ) + 1)} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hx, hlt⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        exact ⟨n, hx, by linarith⟩
      · rintro ⟨n, hx, hle⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨hx, by linarith⟩
    rw [hEq, measure_iUnion_null_iff]
    intro n
    have hlt : c - 1 / ((n : ℝ) + 1) < c := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, hrE, hlt_r⟩ := exists_lt_of_lt_csSup hE_ne hlt
    have hsub : s ∩ {x : Fin d → ℝ | x i₀ ≤ c - 1 / ((n : ℝ) + 1)} ⊆ s ∩ {x | x i₀ ≤ r} :=
      fun x hx => ⟨hx.1, hx.2.trans hlt_r.le⟩
    exact measure_mono_null hsub hrE
  have hgt_zero : μ (s ∩ {x | c < x i₀}) = 0 := by
    have hEq : s ∩ {x : Fin d → ℝ | c < x i₀} =
        ⋃ n : ℕ, s ∩ {x | c + 1 / ((n : ℝ) + 1) < x i₀} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hx, hgt⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        exact ⟨n, hx, by linarith⟩
      · rintro ⟨n, hx, hgt⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨hx, by linarith⟩
    rw [hEq, measure_iUnion_null_iff]
    intro n
    have hnotE : c + 1 / ((n : ℝ) + 1) ∉ E := by
      intro hmem
      have hle := le_csSup hE_bdd hmem
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have h0 := (hdich {x | x i₀ ≤ c + 1 / ((n : ℝ) + 1)} (hle_m _)).resolve_left hnotE
    rwa [hcompl_eq] at h0
  have heq_zero : μ (s ∩ {x | x i₀ = c}) = 0 := by
    let f : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i₀
    have hf : f ≠ 0 := by
      intro h0
      have := congrArg (fun g : (Fin d → ℝ) →ₗ[ℝ] ℝ => g (fun _ => 1)) h0
      simp [f] at this
    exact measure_mono_null Set.inter_subset_right (hnull f c hf)
  have hsub : s ⊆ (s ∩ {x | x i₀ < c}) ∪ (s ∩ {x | c < x i₀}) ∪ (s ∩ {x | x i₀ = c}) := by
    intro x hx
    rcases lt_trichotomy (x i₀) c with h | h | h
    · exact Or.inl (Or.inl ⟨hx, h⟩)
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl (Or.inr ⟨hx, h⟩)
  have hs0 : μ s = 0 := by
    refine le_antisymm ?_ bot_le
    calc μ s ≤ μ ((s ∩ {x | x i₀ < c}) ∪ (s ∩ {x | c < x i₀}) ∪ (s ∩ {x | x i₀ = c})) :=
          measure_mono hsub
      _ ≤ μ (s ∩ {x | x i₀ < c}) + μ (s ∩ {x | c < x i₀}) + μ (s ∩ {x | x i₀ = c}) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ = 0 := by rw [hlt_zero, hgt_zero, heq_zero]; simp
  exact hμs.ne' hs0

theorem prove_claim_10 : claim_10 := by
  intro d hd ε hε
  obtain ⟨c_d, hc_pos, h25⟩ := prove_claim_25 d hd
  obtain ⟨K, hK_ge, hK⟩ := prove_claim_17 c_d ε hc_pos hε (d + 1) (by omega)
  refine ⟨K, hK_ge, ?_⟩
  intro k hk q μ hfin hnull
  have : IsFiniteMeasure μ := hfin
  have : NoAtoms μ := hyperplaneNull_noAtoms hd hnull
  let E_q : Set (Finset (Fin d → ℝ)) :=
    {e | e.card = d + 1 ∧ q ∈ convexHull ℝ (e : Set (Fin d → ℝ))}
  have hE_unif : ∀ e ∈ E_q, e.card = d + 1 := fun _ he => he.1
  have hE_struct : IsStructured μ (d + 1) E_q c_d := by
    intro S hS_meas hS_disj
    obtain ⟨Y, hY_meas, hY_sub, hY_mass, hY_hom⟩ := h25 μ hfin hnull S hS_meas q
    have hY_disj : Pairwise (Function.onFun Disjoint Y) :=
      fun i j hij => (hS_disj hij).mono (hY_sub i) (hY_sub j)
    have hmem_iff : ∀ [DecidableEq (Fin d → ℝ)] (v : Fin (d + 1) → (Fin d → ℝ)), (∀ i, v i ∈ Y i) →
        (Finset.univ.image v ∈ E_q ↔ q ∈ convexHull ℝ (Set.range v)) := by
      intro _ v hv
      have hinj : Function.Injective v := by
        intro i j heq
        by_contra hne
        exact Set.disjoint_left.mp (hY_disj hne) (hv i) (heq ▸ hv j)
      have hcard : (Finset.univ.image v).card = d + 1 := by
        rw [Finset.card_image_of_injective _ hinj]; simp
      have hcoe : ((Finset.univ.image v : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) = Set.range v := by
        ext x; simp
      simp only [E_q, Set.mem_ofPred_eq, hcard, hcoe, true_and]
    refine ⟨Y, hY_meas, hY_sub, hY_mass, hY_disj, ?_⟩
    rcases hY_hom with hall | hnone
    · exact Or.inl fun v hv => (@hmem_iff (Classical.decEq _) v hv).mpr (hall v hv)
    · exact Or.inr fun v hv => fun h => hnone v hv ((@hmem_iff (Classical.decEq _) v hv).mp h)
  obtain ⟨P, hP_meas, hP_disj, hP_univ, hP_eq, hP_bad⟩ :=
    hK (Fin d → ℝ) μ E_q hE_unif hE_struct k hk
  refine ⟨P, hP_meas, hP_disj, hP_univ, hP_eq, ?_⟩
  have hfilter_eq :
      ((Finset.univ : Finset (Fin k)).powersetCard (d + 1)).filter
        (fun I => ¬ IsHomogeneousSub q P I) =
      ((Finset.univ : Finset (Fin k)).powersetCard (d + 1)).filter
        (fun I => ¬ IsHomogeneousHypSub E_q P I) := by
    refine Finset.filter_congr fun I hI => ?_
    have hIcard : I.card = d + 1 := (Finset.mem_powersetCard.mp hI).2
    have hmem_iff : ∀ [DecidableEq (Fin d → ℝ)] (v : I → (Fin d → ℝ)), (∀ i : I, v i ∈ P i.1) →
        (Finset.univ.image v ∈ E_q ↔ q ∈ convexHull ℝ (Set.range v)) := by
      intro _ v hv
      have hinj : Function.Injective v := by
        intro i j heq
        by_contra hne
        have hne1 : i.1 ≠ j.1 := fun h => hne (Subtype.ext h)
        exact Set.disjoint_left.mp (hP_disj hne1) (hv i) (heq ▸ hv j)
      have hcard : (Finset.univ.image v).card = d + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hIcard]
      have hcoe : ((Finset.univ.image v : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) = Set.range v := by
        ext x; simp
      simp only [E_q, Set.mem_ofPred_eq, hcard, hcoe, true_and]
    refine not_congr ⟨?_, ?_⟩
    · rintro (hall | hnone)
      · exact Or.inl fun v hv => (@hmem_iff (Classical.decEq _) v hv).mpr (hall v hv)
      · exact Or.inr fun v hv => fun h => hnone v hv ((@hmem_iff (Classical.decEq _) v hv).mp h)
    · rintro (hall | hnone)
      · exact Or.inl fun v hv => (@hmem_iff (Classical.decEq _) v hv).mp (hall v hv)
      · exact Or.inr fun v hv => fun h => hnone v hv ((@hmem_iff (Classical.decEq _) v hv).mpr h)
  rw [hfilter_eq]
  exact hP_bad

/-! Part 1: 2D geometry primitives and Lemma 3.2 (`claim_16`) + refutation -/

def cross2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

def dot2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1

noncomputable def unitDir (θ : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then Real.cos θ else Real.sin θ

noncomputable def normalDir (θ : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then -Real.sin θ else Real.cos θ

lemma unitDir_zero (θ : ℝ) : unitDir θ 0 = Real.cos θ := rfl
lemma unitDir_one (θ : ℝ) : unitDir θ 1 = Real.sin θ := rfl
lemma normalDir_zero (θ : ℝ) : normalDir θ 0 = -Real.sin θ := rfl
lemma normalDir_one (θ : ℝ) : normalDir θ 1 = Real.cos θ := rfl

lemma continuous_unitDir : Continuous unitDir := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = 0
  · subst hi; exact Real.continuous_cos
  · have h1 : i = 1 := by omega
    subst h1; exact Real.continuous_sin

lemma continuous_normalDir : Continuous normalDir := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = 0
  · subst hi; exact Real.continuous_sin.neg
  · have h1 : i = 1 := by omega
    subst h1; exact Real.continuous_cos

lemma cross2_unitDir_eq_dot2_normalDir (θ : ℝ) (v : Fin 2 → ℝ) :
    cross2 (unitDir θ) v = dot2 (normalDir θ) v := by
  simp only [cross2, dot2, unitDir_zero, unitDir_one, normalDir_zero, normalDir_one]
  ring

lemma cross2_unitDir_unitDir (θ φ : ℝ) :
    cross2 (unitDir θ) (unitDir φ) = Real.sin (φ - θ) := by
  simp only [cross2, unitDir_zero, unitDir_one, Real.sin_sub]
  ring

lemma dot2_unitDir_unitDir (θ φ : ℝ) :
    dot2 (unitDir θ) (unitDir φ) = Real.cos (φ - θ) := by
  simp only [dot2, unitDir_zero, unitDir_one, Real.cos_sub]
  ring

lemma unitDir_add_pi (θ : ℝ) : unitDir (θ + Real.pi) = -unitDir θ := by
  ext i; fin_cases i <;> simp [unitDir, Real.cos_add_pi, Real.sin_add_pi]

lemma normalDir_add_pi (θ : ℝ) : normalDir (θ + Real.pi) = -normalDir θ := by
  ext i; fin_cases i <;> simp [normalDir, Real.cos_add_pi, Real.sin_add_pi]

lemma cross2_neg_left (u v : Fin 2 → ℝ) : cross2 (-u) v = -cross2 u v := by
  simp only [cross2, Pi.neg_apply]; ring

lemma cross2_neg_right (u v : Fin 2 → ℝ) : cross2 u (-v) = -cross2 u v := by
  simp only [cross2, Pi.neg_apply]; ring

lemma cross2_add_right (u v w : Fin 2 → ℝ) : cross2 u (v + w) = cross2 u v + cross2 u w := by
  simp only [cross2, Pi.add_apply]; ring

lemma cross2_add_left (u v w : Fin 2 → ℝ) : cross2 (u + v) w = cross2 u w + cross2 v w := by
  simp only [cross2, Pi.add_apply]; ring

lemma cross2_smul_right (u v : Fin 2 → ℝ) (c : ℝ) : cross2 u (c • v) = c * cross2 u v := by
  simp only [cross2, Pi.smul_apply, smul_eq_mul]; ring

lemma cross2_smul_left (u v : Fin 2 → ℝ) (c : ℝ) : cross2 (c • u) v = c * cross2 u v := by
  simp only [cross2, Pi.smul_apply, smul_eq_mul]; ring

lemma cross2_self (u : Fin 2 → ℝ) : cross2 u u = 0 := by
  simp only [cross2]; ring

lemma cross2_antisymm (u v : Fin 2 → ℝ) : cross2 u v = -cross2 v u := by
  simp only [cross2]; ring

lemma cross2_decomp (a b d : Fin 2 → ℝ) :
    cross2 a b • d = cross2 d b • a + cross2 a d • b := by
  ext i; fin_cases i
  · show cross2 a b * d 0 = cross2 d b * a 0 + cross2 a d * b 0
    simp only [cross2]; ring
  · show cross2 a b * d 1 = cross2 d b * a 1 + cross2 a d * b 1
    simp only [cross2]; ring

noncomputable def ray6 (α : Fin 3 → ℝ) (i : Fin 6) : Fin 2 → ℝ :=
  match i.1 with
  | 0 => unitDir (α 0)
  | 1 => unitDir (α 1)
  | 2 => unitDir (α 2)
  | 3 => -unitDir (α 0)
  | 4 => -unitDir (α 1)
  | _ => -unitDir (α 2)

def openSector6 (p : Fin 2 → ℝ) (α : Fin 3 → ℝ) (i : Fin 6) : Set (Fin 2 → ℝ) :=
  {x | 0 < cross2 (ray6 α i) (x - p) ∧ 0 < cross2 (x - p) (ray6 α (i + 1))}

/-- Lemma 3.2 (Ceder's 6-partition theorem, as printed without general position). -/
def claim_16 : Prop :=
  ∀ (P : Finset (Fin 2 → ℝ)), 6 ∣ P.card →
    ∃ (p : Fin 2 → ℝ) (α : Fin 3 → ℝ),
      0 ≤ α 0 ∧ α 0 < α 1 ∧ α 1 < α 2 ∧ α 2 < Real.pi ∧
      ∃ S : Fin 6 → Finset (Fin 2 → ℝ),
        (∀ i, S i ⊆ P) ∧
        (∀ i, (S i).card = P.card / 6) ∧
        Pairwise (Function.onFun Disjoint S) ∧
        (∀ i, ∀ x ∈ S i, x ∈ closure (openSector6 p α i))

lemma closure_openSector6_subset (p : Fin 2 → ℝ) (α : Fin 3 → ℝ) (i : Fin 6) :
    closure (openSector6 p α i) ⊆
      {x | 0 ≤ cross2 (ray6 α i) (x - p) ∧ 0 ≤ cross2 (x - p) (ray6 α (i + 1))} := by
  refine closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩) ?_
  have hc1 : Continuous (fun x : Fin 2 → ℝ => cross2 (ray6 α i) (x - p)) := by
    unfold cross2; fun_prop
  have hc2 : Continuous (fun x : Fin 2 → ℝ => cross2 (x - p) (ray6 α (i + 1))) := by
    unfold cross2; fun_prop
  exact (isClosed_le continuous_const hc1).inter (isClosed_le continuous_const hc2)

theorem refute_claim_16 : ¬ claim_16 := by
  intro h
  let f : Fin 6 → (Fin 2 → ℝ) := fun k => ![(k.1 : ℝ), 0]
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h0 := congrFun hab 0
    simp only [f, Matrix.cons_val_zero, Nat.cast_inj] at h0
    exact Fin.ext h0
  let P : Finset (Fin 2 → ℝ) := Finset.univ.image f
  have hP_card : P.card = 6 := by
    rw [Finset.card_image_of_injective _ hf_inj]; simp
  obtain ⟨p, α, hα0, hα01, hα12, hα2pi, S, hSsub, hScard, hSdisj, hScl⟩ := h P (by rw [hP_card])
  have hS1_ne : (S 1).Nonempty := Finset.card_pos.mp (by rw [hScard 1, hP_card]; norm_num)
  have hS4_ne : (S 4).Nonempty := Finset.card_pos.mp (by rw [hScard 4, hP_card]; norm_num)
  rcases hS1_ne with ⟨x₁, hx₁⟩
  rcases hS4_ne with ⟨x₄, hx₄⟩
  have hx₁_y : x₁ 1 = 0 := by
    rcases Finset.mem_image.mp (hSsub 1 hx₁) with ⟨k, _, rfl⟩; simp [f]
  have hx₄_y : x₄ 1 = 0 := by
    rcases Finset.mem_image.mp (hSsub 4 hx₄) with ⟨k, _, rfl⟩; simp [f]
  have hcl1 := closure_openSector6_subset p α 1 (hScl 1 x₁ hx₁)
  have hcl4 := closure_openSector6_subset p α 4 (hScl 4 x₄ hx₄)
  have hsin1 : 0 < Real.sin (α 1) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin2 : 0 < Real.sin (α 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hα2pi
  have hsin12 : 0 < Real.sin (α 2 - α 1) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcr12 : cross2 (unitDir (α 1)) (unitDir (α 2)) = Real.sin (α 2 - α 1) :=
    cross2_unitDir_unitDir (α 1) (α 2)
  -- Analyze x₁ ∈ W₁
  have h1a : 0 ≤ cross2 (unitDir (α 1)) (x₁ - p) := by simpa [ray6] using hcl1.1
  have h1b : 0 ≤ cross2 (x₁ - p) (unitDir (α 2)) := by
    have : ((1 : Fin 6) + 1) = 2 := by decide
    rw [this] at hcl1; simpa [ray6] using hcl1.2
  have hdec1_y : Real.sin (α 2 - α 1) * (-p 1) =
      cross2 (x₁ - p) (unitDir (α 2)) * Real.sin (α 1) +
      cross2 (unitDir (α 1)) (x₁ - p) * Real.sin (α 2) := by
    have h := congrFun (cross2_decomp (unitDir (α 1)) (unitDir (α 2)) (x₁ - p)) 1
    rw [hcr12] at h
    simpa [unitDir, hx₁_y] using h
  have hp1_le : p 1 ≤ 0 := by nlinarith
  -- Analyze x₄ ∈ W₄
  have h4a : 0 ≤ cross2 (-unitDir (α 1)) (x₄ - p) := by simpa [ray6] using hcl4.1
  have h4b : 0 ≤ cross2 (x₄ - p) (-unitDir (α 2)) := by
    have : ((4 : Fin 6) + 1) = 5 := by decide
    rw [this] at hcl4; simpa [ray6] using hcl4.2
  have hcr45 : cross2 (-unitDir (α 1)) (-unitDir (α 2)) = Real.sin (α 2 - α 1) := by
    rw [cross2_neg_left, cross2_neg_right, neg_neg, hcr12]
  have hdec4_y : Real.sin (α 2 - α 1) * (-p 1) =
      cross2 (x₄ - p) (-unitDir (α 2)) * (-Real.sin (α 1)) +
      cross2 (-unitDir (α 1)) (x₄ - p) * (-Real.sin (α 2)) := by
    have h := congrFun (cross2_decomp (-unitDir (α 1)) (-unitDir (α 2)) (x₄ - p)) 1
    rw [hcr45] at h
    simpa [unitDir, hx₄_y] using h
  have hp1_ge : 0 ≤ p 1 := by nlinarith
  have hp1_eq : p 1 = 0 := le_antisymm hp1_le hp1_ge
  -- Since p 1 = 0, both x₁ and x₄ equal p!
  have hx₁_eq : x₁ = p := by
    rw [hp1_eq, neg_zero, mul_zero] at hdec1_y
    have hc1a0 : cross2 (unitDir (α 1)) (x₁ - p) = 0 := by nlinarith
    have hc1b0 : cross2 (x₁ - p) (unitDir (α 2)) = 0 := by nlinarith
    have hdec1_x := congrFun (cross2_decomp (unitDir (α 1)) (unitDir (α 2)) (x₁ - p)) 0
    rw [hcr12, hc1a0, hc1b0] at hdec1_x
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, zero_mul, add_zero] at hdec1_x
    have hx0 : x₁ 0 = p 0 := by nlinarith
    ext j; fin_cases j
    · exact hx0
    · show x₁ 1 = p 1; rw [hx₁_y, hp1_eq]
  have hx₄_eq : x₄ = p := by
    rw [hp1_eq, neg_zero, mul_zero] at hdec4_y
    have hc4a0 : cross2 (-unitDir (α 1)) (x₄ - p) = 0 := by nlinarith
    have hc4b0 : cross2 (x₄ - p) (-unitDir (α 2)) = 0 := by nlinarith
    have hdec4_x := congrFun (cross2_decomp (-unitDir (α 1)) (-unitDir (α 2)) (x₄ - p)) 0
    rw [hcr45, hc4a0, hc4b0] at hdec4_x
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, zero_mul, add_zero] at hdec4_x
    have hx0 : x₄ 0 = p 0 := by nlinarith
    ext j; fin_cases j
    · exact hx0
    · show x₄ 1 = p 1; rw [hx₄_y, hp1_eq]
  have hne : (1 : Fin 6) ≠ 4 := by decide
  exact Finset.disjoint_left.mp (hSdisj hne) hx₁ (hx₁_eq.trans hx₄_eq.symm ▸ hx₄)

/-! Part 2: Closed cones, Bukh's 8/20 triangle lemma, and Continuous Ceder -/

def closedCone (p : Fin 2 → ℝ) (α β : ℝ) : Set (Fin 2 → ℝ) :=
  {x | ∃ (r θ : ℝ), 0 ≤ r ∧ α ≤ θ ∧ θ ≤ β ∧ x = p + r • unitDir θ}

/-- Standard angular wedge in [0, π] from θ counterclockwise by φ. -/
def upperWedge (p : Fin 2 → ℝ) (θ φ : ℝ) : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ cross2 (unitDir θ) (x - p) ∧ 0 ≤ cross2 (x - p) (unitDir (θ + φ))}

lemma closedCone_eq_upperWedge {p : Fin 2 → ℝ} {θ φ : ℝ} (h0 : 0 < φ) (hpi : φ < Real.pi) :
    closedCone p θ (θ + φ) = upperWedge p θ φ := by
  ext x
  constructor
  · rintro ⟨r, ψ, hr, h1, h2, rfl⟩
    simp only [upperWedge, Set.mem_ofPred_eq, add_sub_cancel_left,
      cross2_smul_right, cross2_smul_left, cross2_unitDir_unitDir]
    refine ⟨mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)),
      mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))⟩
  · rintro ⟨hc1, hc2⟩
    have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 hpi
    have hcr : cross2 (unitDir θ) (unitDir (θ + φ)) = Real.sin φ := by
      rw [cross2_unitDir_unitDir]; ring_nf
    let a : ℝ := cross2 (x - p) (unitDir (θ + φ)) / Real.sin φ
    let b : ℝ := cross2 (unitDir θ) (x - p) / Real.sin φ
    have ha : 0 ≤ a := div_nonneg hc2 hsin.le
    have hb : 0 ≤ b := div_nonneg hc1 hsin.le
    have hvec : x - p = a • unitDir θ + b • unitDir (θ + φ) := by
      have hdec := cross2_decomp (unitDir θ) (unitDir (θ + φ)) (x - p)
      rw [hcr] at hdec
      ext j
      have hj := congrFun hdec j
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, a, b] at hj ⊢
      have hne := hsin.ne'
      field_simp [hne]
      linarith
    -- Write a • unitDir θ + b • unitDir (θ + φ) = r • unitDir ψ with ψ ∈ [θ, θ + φ]
    by_cases hab : a = 0 ∧ b = 0
    · refine ⟨0, θ, le_refl 0, le_refl θ, by linarith, ?_⟩
      ext j; have hj := congrFun hvec j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hab.1, hab.2, zero_mul, add_zero] at hj ⊢; linarith
    · let u : ℝ := a + b * Real.cos φ
      let v : ℝ := b * Real.sin φ
      let r : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
      have huv_pos : 0 < u ^ 2 + v ^ 2 := by
        have hcos : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
        have hval : u ^ 2 + v ^ 2 = a ^ 2 + 2 * a * b * Real.cos φ + b ^ 2 := by
          simp only [u, v]
          calc (a + b * Real.cos φ) ^ 2 + (b * Real.sin φ) ^ 2
              = a ^ 2 + 2 * a * b * Real.cos φ + b ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
            _ = a ^ 2 + 2 * a * b * Real.cos φ + b ^ 2 := by rw [hcos, mul_one]
        by_cases hb0 : b = 0
        · have ha0 : a ≠ 0 := fun h => hab ⟨h, hb0⟩
          rw [hval, hb0]; simp [sq_pos_iff.mpr ha0]
        · have hv_pos : 0 < v ^ 2 := sq_pos_of_pos (mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hsin)
          linarith [sq_nonneg u]
      have hr_pos : 0 < r := Real.sqrt_pos.mpr huv_pos
      have hr_sq : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt huv_pos.le
      have hcu : -1 ≤ u / r ∧ u / r ≤ 1 := by
        have hle : |u| ≤ r := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
        rw [abs_le] at hle
        exact ⟨(le_div_iff₀ hr_pos).mpr (by linarith), (div_le_iff₀ hr_pos).mpr (by linarith)⟩
      let δ : ℝ := Real.arccos (u / r)
      have hδ0 : 0 ≤ δ := Real.arccos_nonneg _
      have hδpi : δ ≤ Real.pi := Real.arccos_le_pi _
      have hcos_δ : Real.cos δ = u / r := Real.cos_arccos hcu.1 hcu.2
      have hsin_δ : Real.sin δ = v / r := by
        have hv_nn : 0 ≤ v / r := div_nonneg (mul_nonneg hb hsin.le) hr_pos.le
        have hsq : (Real.sin δ) ^ 2 = (v / r) ^ 2 := by
          have := Real.sin_sq_add_cos_sq δ
          rw [hcos_δ] at this
          have hne := hr_pos.ne'
          field_simp [hne] at this ⊢
          nlinarith
        have hsin_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 hδpi
        nlinarith
      have hδ_le_φ : δ ≤ φ := by
        have hsin_sub : Real.sin (φ - δ) = a * Real.sin φ / r := by
          rw [Real.sin_sub, hcos_δ, hsin_δ]
          simp only [u, v]
          have hne := hr_pos.ne'
          field_simp [hne]; ring
        have hnn : 0 ≤ Real.sin (φ - δ) := by rw [hsin_sub]; positivity
        by_contra hgt; push Not at hgt
        have hneg : Real.sin (φ - δ) < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith)
          rw [← neg_sub, Real.sin_neg] at this
          linarith
        linarith
      refine ⟨r, θ + δ, hr_pos.le, by linarith, by linarith, ?_⟩
      have hr_cos : r * Real.cos δ = u := by rw [hcos_δ, mul_div_cancel₀ _ hr_pos.ne']
      have hr_sin : r * Real.sin δ = v := by rw [hsin_δ, mul_div_cancel₀ _ hr_pos.ne']
      simp only [u, v] at hr_cos hr_sin
      ext j; fin_cases j
      · show x 0 = p 0 + r * unitDir (θ + δ) 0
        have hj := congrFun hvec 0
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitDir_zero,
          Real.cos_add] at hj ⊢
        calc x 0 = p 0 + (x 0 - p 0) := by ring
          _ = p 0 + ((a + b * Real.cos φ) * Real.cos θ - (b * Real.sin φ) * Real.sin θ) := by
              rw [hj]; ring
          _ = p 0 + ((r * Real.cos δ) * Real.cos θ - (r * Real.sin δ) * Real.sin θ) := by
              rw [← hr_cos, ← hr_sin]
          _ = p 0 + r * (Real.cos θ * Real.cos δ - Real.sin θ * Real.sin δ) := by ring
      · show x 1 = p 1 + r * unitDir (θ + δ) 1
        have hj := congrFun hvec 1
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitDir_one,
          Real.sin_add] at hj ⊢
        calc x 1 = p 1 + (x 1 - p 1) := by ring
          _ = p 1 + ((a + b * Real.cos φ) * Real.sin θ + (b * Real.sin φ) * Real.cos θ) := by
              rw [hj]; ring
          _ = p 1 + ((r * Real.cos δ) * Real.sin θ + (r * Real.sin δ) * Real.cos θ) := by
              rw [← hr_cos, ← hr_sin]
          _ = p 1 + r * (Real.sin θ * Real.cos δ + Real.cos θ * Real.sin δ) := by ring

/-- 2D triangle containment via three sorted polar angles with all gaps ≤ π. -/
lemma mem_convexHull_of_three_angles {p x₀ x₁ x₂ : Fin 2 → ℝ}
    {r₀ r₁ r₂ θ₀ θ₁ θ₂ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hx₀ : x₀ = p + r₀ • unitDir θ₀)
    (hx₁ : x₁ = p + r₁ • unitDir θ₁)
    (hx₂ : x₂ = p + r₂ • unitDir θ₂)
    (_h01_nn : 0 ≤ θ₁ - θ₀) (h01_pi : θ₁ - θ₀ ≤ Real.pi)
    (_h12_nn : 0 ≤ θ₂ - θ₁) (h12_pi : θ₂ - θ₁ ≤ Real.pi)
    (_h20_nn : 0 ≤ θ₀ + 2 * Real.pi - θ₂) (h20_pi : θ₀ + 2 * Real.pi - θ₂ ≤ Real.pi) :
    p ∈ convexHull ℝ ({x₀, x₁, x₂} : Set (Fin 2 → ℝ)) := by
  have hmem0 : x₀ ∈ ({x₀, x₁, x₂} : Set (Fin 2 → ℝ)) := by simp
  have hmem1 : x₁ ∈ ({x₀, x₁, x₂} : Set (Fin 2 → ℝ)) := by simp
  have hmem2 : x₂ ∈ ({x₀, x₁, x₂} : Set (Fin 2 → ℝ)) := by simp
  -- Degenerate cases where some r_i = 0
  by_cases hrz0 : r₀ = 0
  · rw [hrz0, zero_smul, add_zero] at hx₀; rw [← hx₀]; exact subset_convexHull ℝ _ hmem0
  by_cases hrz1 : r₁ = 0
  · rw [hrz1, zero_smul, add_zero] at hx₁; rw [← hx₁]; exact subset_convexHull ℝ _ hmem1
  by_cases hrz2 : r₂ = 0
  · rw [hrz2, zero_smul, add_zero] at hx₂; rw [← hx₂]; exact subset_convexHull ℝ _ hmem2
  have hr₀p : 0 < r₀ := lt_of_le_of_ne hr₀ (Ne.symm hrz0)
  have hr₁p : 0 < r₁ := lt_of_le_of_ne hr₁ (Ne.symm hrz1)
  have hr₂p : 0 < r₂ := lt_of_le_of_ne hr₂ (Ne.symm hrz2)
  -- Check if any opposite pair has angle gap = π (collinear through p!)
  by_cases hg01 : θ₁ - θ₀ = Real.pi
  · have hθ₁ : θ₁ = θ₀ + Real.pi := by linarith
    have hu1 : unitDir θ₁ = -unitDir θ₀ := by rw [hθ₁, unitDir_add_pi]
    let t := r₀ / (r₀ + r₁)
    have hcomb : (1 - t) • x₀ + t • x₁ = p := by
      rw [hx₀, hx₁, hu1]
      ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, t]
      have hne : r₀ + r₁ ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [← hcomb]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hmem0) (subset_convexHull ℝ _ hmem1)
      (by simp only [t]; rw [sub_nonneg, div_le_one (by linarith)]; linarith)
      (div_nonneg hr₀p.le (by linarith)) (by ring)
  by_cases hg12 : θ₂ - θ₁ = Real.pi
  · have hθ₂ : θ₂ = θ₁ + Real.pi := by linarith
    have hu2 : unitDir θ₂ = -unitDir θ₁ := by rw [hθ₂, unitDir_add_pi]
    let t := r₁ / (r₁ + r₂)
    have hcomb : (1 - t) • x₁ + t • x₂ = p := by
      rw [hx₁, hx₂, hu2]
      ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, t]
      have hne : r₁ + r₂ ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [← hcomb]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hmem1) (subset_convexHull ℝ _ hmem2)
      (by simp only [t]; rw [sub_nonneg, div_le_one (by linarith)]; linarith)
      (div_nonneg hr₁p.le (by linarith)) (by ring)
  by_cases hg20 : θ₀ + 2 * Real.pi - θ₂ = Real.pi
  · have hθ₂ : θ₂ = θ₀ + Real.pi := by linarith
    have hu2 : unitDir θ₂ = -unitDir θ₀ := by rw [hθ₂, unitDir_add_pi]
    let t := r₀ / (r₀ + r₂)
    have hcomb : (1 - t) • x₀ + t • x₂ = p := by
      rw [hx₀, hx₂, hu2]
      ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, t]
      have hne : r₀ + r₂ ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [← hcomb]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hmem0) (subset_convexHull ℝ _ hmem2)
      (by simp only [t]; rw [sub_nonneg, div_le_one (by linarith)]; linarith)
      (div_nonneg hr₀p.le (by linarith)) (by ring)
  -- Now all 3 gaps are strictly < π, hence also strictly > 0 (since sum of 3 gaps = 2π)
  have h01_lt : θ₁ - θ₀ < Real.pi := lt_of_le_of_ne h01_pi hg01
  have h12_lt : θ₂ - θ₁ < Real.pi := lt_of_le_of_ne h12_pi hg12
  have h20_lt : θ₀ + 2 * Real.pi - θ₂ < Real.pi := lt_of_le_of_ne h20_pi hg20
  have hs01 : 0 < Real.sin (θ₁ - θ₀) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h01_lt
  have hs12 : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h12_lt
  have hs20 : 0 < Real.sin (θ₀ + 2 * Real.pi - θ₂) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h20_lt
  -- Explicit positive barycentric weights: c₀ = sin(θ₂-θ₁)/r₀, c₁ = sin(θ₀+2π-θ₂)/r₁, c₂ = sin(θ₁-θ₀)/r₂
  let c₀ : ℝ := Real.sin (θ₂ - θ₁) / r₀
  let c₁ : ℝ := Real.sin (θ₀ + 2 * Real.pi - θ₂) / r₁
  let c₂ : ℝ := Real.sin (θ₁ - θ₀) / r₂
  have hc₀ : 0 < c₀ := div_pos hs12 hr₀p
  have hc₁ : 0 < c₁ := div_pos hs20 hr₁p
  have hc₂ : 0 < c₂ := div_pos hs01 hr₂p
  let S : ℝ := c₀ + c₁ + c₂
  have hS : 0 < S := by positivity
  -- Verify trig identity: sin(θ₂ - θ₁) • u(θ₀) + sin(θ₀ + 2π - θ₂) • u(θ₁) + sin(θ₁ - θ₀) • u(θ₂) = 0
  have htrig : Real.sin (θ₂ - θ₁) • unitDir θ₀ +
      Real.sin (θ₀ + 2 * Real.pi - θ₂) • unitDir θ₁ +
      Real.sin (θ₁ - θ₀) • unitDir θ₂ = 0 := by
    have h20_eq : Real.sin (θ₀ + 2 * Real.pi - θ₂) = Real.sin (θ₀ - θ₂) := by
      have : θ₀ + 2 * Real.pi - θ₂ = (θ₀ - θ₂) + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi]
    rw [h20_eq]
    ext j; fin_cases j
    · show Real.sin (θ₂ - θ₁) * unitDir θ₀ 0 + Real.sin (θ₀ - θ₂) * unitDir θ₁ 0 +
          Real.sin (θ₁ - θ₀) * unitDir θ₂ 0 = 0
      simp only [unitDir_zero, Real.sin_sub]; ring
    · show Real.sin (θ₂ - θ₁) * unitDir θ₀ 1 + Real.sin (θ₀ - θ₂) * unitDir θ₁ 1 +
          Real.sin (θ₁ - θ₀) * unitDir θ₂ 1 = 0
      simp only [unitDir_one, Real.sin_sub]; ring
  have hcomb : (c₀ / S) • x₀ + (c₁ / S) • x₁ + (c₂ / S) • x₂ = p := by
    rw [hx₀, hx₁, hx₂]
    ext j
    have htj := congrFun htrig j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at htj ⊢
    have hcr0 : c₀ * r₀ = Real.sin (θ₂ - θ₁) := div_mul_cancel₀ _ hr₀p.ne'
    have hcr1 : c₁ * r₁ = Real.sin (θ₀ + 2 * Real.pi - θ₂) := div_mul_cancel₀ _ hr₁p.ne'
    have hcr2 : c₂ * r₂ = Real.sin (θ₁ - θ₀) := div_mul_cancel₀ _ hr₂p.ne'
    have hS_ne : S ≠ 0 := hS.ne'
    calc c₀ / S * (p j + r₀ * unitDir θ₀ j) + c₁ / S * (p j + r₁ * unitDir θ₁ j) +
            c₂ / S * (p j + r₂ * unitDir θ₂ j)
        = ((c₀ + c₁ + c₂) / S) * p j +
            (c₀ * r₀ * unitDir θ₀ j + c₁ * r₁ * unitDir θ₁ j + c₂ * r₂ * unitDir θ₂ j) / S := by ring
      _ = 1 * p j + 0 / S := by rw [show c₀ + c₁ + c₂ = S from rfl, div_self hS_ne, hcr0, hcr1, hcr2, htj]
      _ = p j := by ring
  rw [convexHull_eq]
  refine ⟨Fin 3, Finset.univ, ![c₀ / S, c₁ / S, c₂ / S], ![x₀, x₁, x₂], ?_, ?_, fun i _ => by fin_cases i <;> simp, ?_⟩
  · intro i _; fin_cases i
    · show 0 ≤ c₀ / S; positivity
    · show 0 ≤ c₁ / S; positivity
    · show 0 ≤ c₂ / S; positivity
  · rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hS_ne : S ≠ 0 := hS.ne'
    calc c₀ / S + c₁ / S + c₂ / S = (c₀ + c₁ + c₂) / S := by ring
      _ = 1 := div_self hS_ne
  · rw [Finset.centerMass_eq_of_sum_1 _ _ (by
      rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hS_ne : S ≠ 0 := hS.ne'
      calc c₀ / S + c₁ / S + c₂ / S = (c₀ + c₁ + c₂) / S := by ring
        _ = 1 := div_self hS_ne)]
    rw [Fin.sum_univ_three]
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hcomb

noncomputable def ang6 (α : Fin 3 → ℝ) (i : Fin 6) : ℝ :=
  match i.1 with
  | 0 => α 0
  | 1 => α 1
  | 2 => α 2
  | 3 => α 0 + Real.pi
  | 4 => α 1 + Real.pi
  | _ => α 2 + Real.pi

noncomputable def ang6End (α : Fin 3 → ℝ) (i : Fin 6) : ℝ :=
  match i.1 with
  | 0 => α 1
  | 1 => α 2
  | 2 => α 0 + Real.pi
  | 3 => α 1 + Real.pi
  | 4 => α 2 + Real.pi
  | _ => α 0 + 2 * Real.pi

noncomputable def sectorCone6 (p : Fin 2 → ℝ) (α : Fin 3 → ℝ) (i : Fin 6) : Set (Fin 2 → ℝ) :=
  closedCone p (ang6 α i) (ang6End α i)

/-- Bukh's 8/20 triangle lemma: works for any 0 ≤ α₀ ≤ α₁ ≤ α₂ ≤ π (even degenerate!). -/
lemma bukh_eight_of_twenty {p : Fin 2 → ℝ} {α : Fin 3 → ℝ}
    (h01 : α 0 ≤ α 1) (h12 : α 1 ≤ α 2) (h20 : α 2 ≤ α 0 + Real.pi)
    {x : Fin 6 → (Fin 2 → ℝ)} (hx_inj : Function.Injective x)
    (hx_cone : ∀ i : Fin 6, x i ∈ sectorCone6 p α i) :
    8 ≤ (((Finset.univ.image x).powersetCard 3).filter
      (fun T : Finset (Fin 2 → ℝ) => p ∈ convexHull ℝ (T : Set (Fin 2 → ℝ)))).card := by
  choose r θ hr hθ_lo hθ_hi hx_eq using hx_cone
  have hθ0_lo : α 0 ≤ θ 0 := hθ_lo 0
  have hθ0_hi : θ 0 ≤ α 1 := hθ_hi 0
  have hθ1_lo : α 1 ≤ θ 1 := hθ_lo 1
  have hθ1_hi : θ 1 ≤ α 2 := hθ_hi 1
  have hθ2_lo : α 2 ≤ θ 2 := hθ_lo 2
  have hθ2_hi : θ 2 ≤ α 0 + Real.pi := hθ_hi 2
  have hθ3_lo : α 0 + Real.pi ≤ θ 3 := hθ_lo 3
  have hθ3_hi : θ 3 ≤ α 1 + Real.pi := hθ_hi 3
  have hθ4_lo : α 1 + Real.pi ≤ θ 4 := hθ_lo 4
  have hθ4_hi : θ 4 ≤ α 2 + Real.pi := hθ_hi 4
  have hθ5_lo : α 2 + Real.pi ≤ θ 5 := hθ_lo 5
  have hθ5_hi : θ 5 ≤ α 0 + 2 * Real.pi := hθ_hi 5
  -- Helper: any triple (a, b, c) of distinct indices whose shifted angles have gaps in [0, π] gives a good triangle
  let mkTri (a b c : Fin 6) : Finset (Fin 2 → ℝ) := {x a, x b, x c}
  have hmk_in : ∀ (a b c : Fin 6), a ≠ b → a ≠ c → b ≠ c →
      mkTri a b c ∈ (Finset.univ.image x).powersetCard 3 := by
    intro a b c hab hac hbc
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro y hy; simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem x (Finset.mem_univ _)
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hx_inj.ne hbc]
      · simp [hx_inj.ne hab, hx_inj.ne hac]
  -- Define the 8 index-triples explicitly as Finset (Fin 6)
  let t0 : Finset (Fin 6) := {0, 2, 4}
  let t1 : Finset (Fin 6) := {1, 3, 5}
  let t2 : Finset (Fin 6) := if θ 0 + Real.pi ≤ θ 3 then {0, 1, 3} else {0, 3, 4}
  let t3 : Finset (Fin 6) := if θ 0 + Real.pi ≤ θ 3 then {0, 2, 3} else {0, 3, 5}
  let t4 : Finset (Fin 6) := if θ 1 + Real.pi ≤ θ 4 then {1, 2, 4} else {0, 1, 4}
  let t5 : Finset (Fin 6) := if θ 1 + Real.pi ≤ θ 4 then {1, 3, 4} else {1, 4, 5}
  let t6 : Finset (Fin 6) := if θ 2 + Real.pi ≤ θ 5 then {2, 3, 5} else {0, 2, 5}
  let t7 : Finset (Fin 6) := if θ 2 + Real.pi ≤ θ 5 then {2, 4, 5} else {1, 2, 5}
  let L : Fin 8 → Finset (Fin 6) := ![t0, t1, t2, t3, t4, t5, t6, t7]
  -- All 8 Finset (Fin 6) are pairwise distinct (pure finite check!)
  have hL_inj : Function.Injective L := by
    have hsplit : ∀ (b₀ b₁ b₂ : Bool),
        Function.Injective (fun k : Fin 8 =>
          (![({0, 2, 4} : Finset (Fin 6)), {1, 3, 5},
            if b₀ then {0, 1, 3} else {0, 3, 4},
            if b₀ then {0, 2, 3} else {0, 3, 5},
            if b₁ then {1, 2, 4} else {0, 1, 4},
            if b₁ then {1, 3, 4} else {1, 4, 5},
            if b₂ then {2, 3, 5} else {0, 2, 5},
            if b₂ then {2, 4, 5} else {1, 2, 5}] : Fin 8 → Finset (Fin 6)) k) := by
      decide
    simpa [L, t0, t1, t2, t3, t4, t5, t6, t7] using
      hsplit (decide (θ 0 + Real.pi ≤ θ 3)) (decide (θ 1 + Real.pi ≤ θ 4))
        (decide (θ 2 + Real.pi ≤ θ 5))
  have hmap_inj : Function.Injective (fun k : Fin 8 => (L k).image x) := by
    intro a b hab
    apply hL_inj
    ext i
    have := Finset.ext_iff.mp hab (x i)
    simp only [Finset.mem_image] at this
    constructor
    · intro hi; rcases this.mp ⟨i, hi, rfl⟩ with ⟨j, hj, hji⟩; rwa [← hx_inj hji]
    · intro hi; rcases this.mpr ⟨i, hi, rfl⟩ with ⟨j, hj, hji⟩; rwa [← hx_inj hji]
  have hgood : ∀ k : Fin 8,
      (L k).image x ∈ ((Finset.univ.image x).powersetCard 3).filter
        (fun T : Finset (Fin 2 → ℝ) => p ∈ convexHull ℝ (T : Set (Fin 2 → ℝ))) := by
    have hhelper : ∀ (a b c : Fin 6) (s₀ s₁ s₂ : ℝ),
        a ≠ b → a ≠ c → b ≠ c →
        x a = p + r a • unitDir (θ a + s₀ * (2 * Real.pi)) →
        x b = p + r b • unitDir (θ b + s₁ * (2 * Real.pi)) →
        x c = p + r c • unitDir (θ c + s₂ * (2 * Real.pi)) →
        0 ≤ (θ b + s₁ * (2 * Real.pi)) - (θ a + s₀ * (2 * Real.pi)) →
        (θ b + s₁ * (2 * Real.pi)) - (θ a + s₀ * (2 * Real.pi)) ≤ Real.pi →
        0 ≤ (θ c + s₂ * (2 * Real.pi)) - (θ b + s₁ * (2 * Real.pi)) →
        (θ c + s₂ * (2 * Real.pi)) - (θ b + s₁ * (2 * Real.pi)) ≤ Real.pi →
        0 ≤ (θ a + s₀ * (2 * Real.pi)) + 2 * Real.pi - (θ c + s₂ * (2 * Real.pi)) →
        (θ a + s₀ * (2 * Real.pi)) + 2 * Real.pi - (θ c + s₂ * (2 * Real.pi)) ≤ Real.pi →
        (({a, b, c} : Finset (Fin 6)).image x) ∈ ((Finset.univ.image x).powersetCard 3).filter
          (fun T : Finset (Fin 2 → ℝ) => p ∈ convexHull ℝ (T : Set (Fin 2 → ℝ))) := by
      intro a b c s₀ s₁ s₂ hab hac hbc hxa hxb hxc g1 g2 g3 g4 g5 g6
      rw [Finset.mem_filter]
      have himg : ({a, b, c} : Finset (Fin 6)).image x = mkTri a b c := by simp [mkTri]
      rw [himg]
      refine ⟨hmk_in a b c hab hac hbc, ?_⟩
      have hcoe : (mkTri a b c : Set (Fin 2 → ℝ)) = {x a, x b, x c} := by simp [mkTri]
      rw [hcoe]
      exact mem_convexHull_of_three_angles (hr a) (hr b) (hr c) hxa hxb hxc g1 g2 g3 g4 g5 g6
    have hx_0 : ∀ i : Fin 6, x i = p + r i • unitDir (θ i + 0 * (2 * Real.pi)) := fun i => by
      simpa using hx_eq i
    have hx_1 : ∀ i : Fin 6, x i = p + r i • unitDir (θ i + 1 * (2 * Real.pi)) := fun i => by
      have hu : unitDir (θ i + 1 * (2 * Real.pi)) = unitDir (θ i) := by
        ext j; fin_cases j <;> simp [unitDir, Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [hu]; exact hx_eq i
    intro k
    fin_cases k
    · -- t0 = {0, 2, 4}
      exact hhelper 0 2 4 0 0 0 (by decide) (by decide) (by decide)
        (hx_0 0) (hx_0 2) (hx_0 4) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
    · -- t1 = {1, 3, 5}
      exact hhelper 1 3 5 0 0 0 (by decide) (by decide) (by decide)
        (hx_0 1) (hx_0 3) (hx_0 5) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
    · -- t2
      dsimp [L, t2]; split_ifs with h
      · exact hhelper 0 1 3 0 0 0 (by decide) (by decide) (by decide)
          (hx_0 0) (hx_0 1) (hx_0 3) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith)
      · exact hhelper 0 3 4 0 0 0 (by decide) (by decide) (by decide)
          (hx_0 0) (hx_0 3) (hx_0 4) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith)
    · -- t3
      dsimp [L, t3]; split_ifs with h
      · exact hhelper 0 2 3 0 0 0 (by decide) (by decide) (by decide)
          (hx_0 0) (hx_0 2) (hx_0 3) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith)
      · exact hhelper 0 3 5 0 0 0 (by decide) (by decide) (by decide)
          (hx_0 0) (hx_0 3) (hx_0 5) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith)
    · -- t4
      dsimp [L, t4]; split_ifs with h
      · exact hhelper 1 2 4 0 0 0 (by decide) (by decide) (by decide)
          (hx_0 1) (hx_0 2) (hx_0 4) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith)
      · exact hhelper 0 1 4 0 0 0 (by decide) (by decide) (by decide)
          (hx_0 0) (hx_0 1) (hx_0 4) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith)
    · -- t5
      dsimp [L, t5]; split_ifs with h
      · exact hhelper 1 3 4 0 0 0 (by decide) (by decide) (by decide)
          (hx_0 1) (hx_0 3) (hx_0 4) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith)
      · exact hhelper 1 4 5 0 0 0 (by decide) (by decide) (by decide)
          (hx_0 1) (hx_0 4) (hx_0 5) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith)
    · -- t6
      dsimp [L, t6]; split_ifs with h
      · exact hhelper 2 3 5 0 0 0 (by decide) (by decide) (by decide)
          (hx_0 2) (hx_0 3) (hx_0 5) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith)
      · exact hhelper 0 2 5 0 0 0 (by decide) (by decide) (by decide)
          (hx_0 0) (hx_0 2) (hx_0 5) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith)
    · -- t7
      dsimp [L, t7]; split_ifs with h
      · exact hhelper 2 4 5 0 0 0 (by decide) (by decide) (by decide)
          (hx_0 2) (hx_0 4) (hx_0 5) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith)
      · exact hhelper 1 2 5 0 0 0 (by decide) (by decide) (by decide)
          (hx_0 1) (hx_0 2) (hx_0 5) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith)
  have hsub : Finset.univ.image (fun k : Fin 8 => (L k).image x) ⊆
      ((Finset.univ.image x).powersetCard 3).filter
        (fun T : Finset (Fin 2 → ℝ) => p ∈ convexHull ℝ (T : Set (Fin 2 → ℝ))) := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨k, _, rfl⟩
    exact hgood k
  calc 8 = (Finset.univ.image (fun k : Fin 8 => (L k).image x)).card := by
        rw [Finset.card_image_of_injective _ hmap_inj]; simp
    _ ≤ _ := Finset.card_le_card hsub



/-! Part 3: Continuous Ceder 6-Equipartition Theorem -/

def HyperplaneNull2 (μ : Measure (Fin 2 → ℝ)) : Prop :=
  ∀ (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 → μ {x | f x = c} = 0

lemma continuous_cross2_const_left (u p : Fin 2 → ℝ) :
    Continuous (fun x : Fin 2 → ℝ => cross2 u (x - p)) := by
  unfold cross2
  exact (continuous_const.mul ((continuous_apply 1).sub continuous_const)).sub
    (continuous_const.mul ((continuous_apply 0).sub continuous_const))

lemma continuous_cross2_const_right (p v : Fin 2 → ℝ) :
    Continuous (fun x : Fin 2 → ℝ => cross2 (x - p) v) := by
  unfold cross2
  exact (((continuous_apply 0).sub continuous_const).mul continuous_const).sub
    (((continuous_apply 1).sub continuous_const).mul continuous_const)

lemma continuous_dot2_const_left (u : Fin 2 → ℝ) :
    Continuous (fun x : Fin 2 → ℝ => dot2 u x) := by
  unfold dot2
  exact (continuous_const.mul (continuous_apply 0)).add
    (continuous_const.mul (continuous_apply 1))

lemma continuous_unique_sol_Icc {X : Type*} [TopologicalSpace X]
    {F : X → ℝ → ℝ} {a b c : ℝ} (_hab : a ≤ b) (f : X → ℝ)
    (hF_cont : ∀ t ∈ Set.Icc a b, Continuous (fun x => F x t))
    (hf_mem : ∀ x, f x ∈ Set.Icc a b)
    (hf_eq : ∀ x, F x (f x) = c)
    (hF_mono : ∀ x, StrictMonoOn (F x) (Set.Icc a b)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hU1 : ∀ᶠ x in nhds x₀, f x < f x₀ + ε := by
    by_cases htop : b < f x₀ + ε
    · exact Filter.Eventually.of_forall fun x => lt_of_le_of_lt (hf_mem x).2 htop
    · push Not at htop
      let t₁ : ℝ := f x₀ + ε
      have ht₁_mem : t₁ ∈ Set.Icc a b := ⟨by linarith [(hf_mem x₀).1], htop⟩
      have hgt : c < F x₀ t₁ := by
        rw [← hf_eq x₀]
        exact hF_mono x₀ (hf_mem x₀) ht₁_mem (by linarith)
      have hev : ∀ᶠ x in nhds x₀, c < F x t₁ :=
        (hF_cont t₁ ht₁_mem).continuousAt.eventually (isOpen_Ioi.mem_nhds hgt)
      filter_upwards [hev] with x hx
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · dsimp only [t₁] at hx; rw [heq, hf_eq x] at hx; exact lt_irrefl _ hx
      · have := hF_mono x ht₁_mem (hf_mem x) hlt
        rw [hf_eq x] at this; linarith
  have hU2 : ∀ᶠ x in nhds x₀, f x₀ - ε < f x := by
    by_cases hbot : f x₀ - ε < a
    · exact Filter.Eventually.of_forall fun x => lt_of_lt_of_le hbot (hf_mem x).1
    · push Not at hbot
      let t₂ : ℝ := f x₀ - ε
      have ht₂_mem : t₂ ∈ Set.Icc a b := ⟨hbot, by linarith [(hf_mem x₀).2]⟩
      have hlt : F x₀ t₂ < c := by
        rw [← hf_eq x₀]
        exact hF_mono x₀ ht₂_mem (hf_mem x₀) (by linarith)
      have hev : ∀ᶠ x in nhds x₀, F x t₂ < c :=
        (hF_cont t₂ ht₂_mem).continuousAt.eventually (isOpen_Iio.mem_nhds hlt)
      filter_upwards [hev] with x hx
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · dsimp only [t₂] at hx; rw [← heq, hf_eq x] at hx; exact lt_irrefl _ hx
      · have := hF_mono x (hf_mem x) ht₂_mem hlt'
        rw [hf_eq x] at this; linarith
  filter_upwards [hU1, hU2] with x h1 h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma continuous_unique_sol_real {X : Type*} [TopologicalSpace X]
    {F : X → ℝ → ℝ} {c : ℝ} (f : X → ℝ)
    (hF_cont : ∀ t : ℝ, Continuous (fun x => F x t))
    (hf_eq : ∀ x, F x (f x) = c)
    (hF_mono : ∀ x, StrictMono (F x)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hgt : c < F x₀ (f x₀ + ε) := by
    rw [← hf_eq x₀]; exact hF_mono x₀ (by linarith)
  have hlt : F x₀ (f x₀ - ε) < c := by
    rw [← hf_eq x₀]; exact hF_mono x₀ (by linarith)
  have hev1 : ∀ᶠ x in nhds x₀, c < F x (f x₀ + ε) :=
    (hF_cont (f x₀ + ε)).continuousAt.eventually (isOpen_Ioi.mem_nhds hgt)
  have hev2 : ∀ᶠ x in nhds x₀, F x (f x₀ - ε) < c :=
    (hF_cont (f x₀ - ε)).continuousAt.eventually (isOpen_Iio.mem_nhds hlt)
  filter_upwards [hev1, hev2] with x h1 h2
  have hlt1 : f x < f x₀ + ε := by
    by_contra hge; push Not at hge
    have := (hF_mono x).monotone hge
    rw [hf_eq x] at this; linarith
  have hlt2 : f x₀ - ε < f x := by
    by_contra hle; push Not at hle
    have := (hF_mono x).monotone hle
    rw [hf_eq x] at this; linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma continuous_measure_toReal_of_ae_tendsto {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ]
    (S : X → Set (Fin 2 → ℝ)) (hS_meas : ∀ p, MeasurableSet (S p))
    (hae : ∀ (p : X) (q : ℕ → X), Filter.Tendsto q Filter.atTop (nhds p) →
      ∀ᵐ x ∂μ, ∀ᶠ k in Filter.atTop, x ∈ S (q k) ↔ x ∈ S p) :
    Continuous (fun p => (μ (S p)).toReal) := by
  rw [continuous_iff_seqContinuous]
  intro q p hqp
  have hEq : ∀ r : X, (μ (S r)).toReal = ∫ x, (S r).indicator (1 : (Fin 2 → ℝ) → ℝ) x ∂μ := fun r => by
    rw [integral_indicator_one (hS_meas r), Measure.real]
  simp_rw [hEq]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
  · intro k; exact aestronglyMeasurable_const.indicator (hS_meas (q k))
  · intro k; refine Filter.Eventually.of_forall fun x => ?_
    simp only [Set.indicator, Pi.one_apply]; split_ifs <;> norm_num
  · filter_upwards [hae p q hqp] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with k hk
    by_cases hmem : x ∈ S p
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hk.mpr hmem)]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (fun h => hmem (hk.mp h))]

lemma hyperplaneNull2_dot2_normalDir {μ : Measure (Fin 2 → ℝ)} (hnull : HyperplaneNull2 μ)
    (θ t : ℝ) : μ {x | dot2 (normalDir θ) x = t} = 0 := by
  let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => dot2 (normalDir θ) x
      map_add' := fun x y => by simp only [dot2, Pi.add_apply]; ring
      map_smul' := fun r x => by simp only [dot2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hf : f ≠ 0 := by
    intro h0
    have hval := congrArg (fun g : (Fin 2 → ℝ) →ₗ[ℝ] ℝ => g (normalDir θ)) h0
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, dot2,
      normalDir_zero, normalDir_one] at hval
    have h1 := Real.sin_sq_add_cos_sq θ
    nlinarith
  exact hnull f t hf

lemma hyperplaneNull2_cross2_unitDir {μ : Measure (Fin 2 → ℝ)} (hnull : HyperplaneNull2 μ)
    (p : Fin 2 → ℝ) (θ : ℝ) : μ {x | cross2 (unitDir θ) (x - p) = 0} = 0 := by
  have hEq : {x : Fin 2 → ℝ | cross2 (unitDir θ) (x - p) = 0} =
      {x | dot2 (normalDir θ) x = dot2 (normalDir θ) p} := by
    ext x
    simp only [Set.mem_ofPred_eq, cross2_unitDir_eq_dot2_normalDir, dot2, Pi.sub_apply]
    constructor <;> intro h <;> linarith
  rw [hEq]
  exact hyperplaneNull2_dot2_normalDir hnull θ (dot2 (normalDir θ) p)

lemma hyperplaneNull2_cross2_unitDir_right {μ : Measure (Fin 2 → ℝ)} (hnull : HyperplaneNull2 μ)
    (p : Fin 2 → ℝ) (θ : ℝ) : μ {x | cross2 (x - p) (unitDir θ) = 0} = 0 := by
  have hEq : {x : Fin 2 → ℝ | cross2 (x - p) (unitDir θ) = 0} =
      {x | cross2 (unitDir θ) (x - p) = 0} := by
    ext x; simp only [Set.mem_ofPred_eq, cross2_antisymm (x - p) (unitDir θ), neg_eq_zero]
  rw [hEq]
  exact hyperplaneNull2_cross2_unitDir hnull p θ

lemma measurableSet_halfplane (θ t : ℝ) :
    MeasurableSet {x : Fin 2 → ℝ | dot2 (normalDir θ) x ≤ t} :=
  (isClosed_le (continuous_dot2_const_left (normalDir θ)) continuous_const).measurableSet

lemma measurableSet_upperWedge (p : Fin 2 → ℝ) (θ φ : ℝ) :
    MeasurableSet (upperWedge p θ φ) :=
  ((isClosed_le continuous_const (continuous_cross2_const_left (unitDir θ) p)).inter
    (isClosed_le continuous_const (continuous_cross2_const_right p (unitDir (θ + φ))))).measurableSet

lemma continuous_measure_halfplane (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ]
    (hnull : HyperplaneNull2 μ) :
    Continuous (fun q : ℝ × ℝ => (μ {x | dot2 (normalDir q.1) x ≤ q.2}).toReal) := by
  refine continuous_measure_toReal_of_ae_tendsto (X := ℝ × ℝ) μ
    (fun q : ℝ × ℝ => {x | dot2 (normalDir q.1) x ≤ q.2})
    (fun q => measurableSet_halfplane q.1 q.2) ?_
  intro p q hqp
  have hzero : μ {x | dot2 (normalDir p.1) x = p.2} = 0 :=
    hyperplaneNull2_dot2_normalDir hnull p.1 p.2
  have hae : ∀ᵐ x ∂μ, dot2 (normalDir p.1) x ≠ p.2 := by
    rw [ae_iff]
    have hEq : {x : Fin 2 → ℝ | ¬ dot2 (normalDir p.1) x ≠ p.2} =
        {x | dot2 (normalDir p.1) x = p.2} := by ext x; simp
    rw [hEq]; exact hzero
  filter_upwards [hae] with x hx
  have htend : Filter.Tendsto (fun k => dot2 (normalDir (q k).1) x - (q k).2)
      Filter.atTop (nhds (dot2 (normalDir p.1) x - p.2)) := by
    have hc : Continuous (fun r : ℝ × ℝ => dot2 (normalDir r.1) x - r.2) := by
      unfold dot2; simp only [normalDir_zero, normalDir_one]
      exact (((Real.continuous_sin.comp continuous_fst).neg.mul continuous_const).add
        ((Real.continuous_cos.comp continuous_fst).mul continuous_const)).sub continuous_snd
    exact hc.continuousAt.tendsto.comp hqp
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · filter_upwards [htend.eventually (isOpen_Iio (a := (0 : ℝ)).mem_nhds (sub_neg.mpr hlt))] with k hk
    have hk' : dot2 (normalDir (q k).1) x - (q k).2 < 0 := hk
    constructor <;> intro _ <;> linarith
  · filter_upwards [htend.eventually (isOpen_Ioi (a := (0 : ℝ)).mem_nhds (sub_pos.mpr hgt))] with k hk
    have hk' : 0 < dot2 (normalDir (q k).1) x - (q k).2 := hk
    constructor <;> intro h <;> linarith

lemma continuous_measure_upperWedge (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ]
    (hnull : HyperplaneNull2 μ) :
    Continuous (fun q : (Fin 2 → ℝ) × ℝ × ℝ => (μ (upperWedge q.1 q.2.1 q.2.2)).toReal) := by
  refine continuous_measure_toReal_of_ae_tendsto (X := (Fin 2 → ℝ) × ℝ × ℝ) μ
    (fun q : (Fin 2 → ℝ) × ℝ × ℝ => upperWedge q.1 q.2.1 q.2.2)
    (fun q => measurableSet_upperWedge q.1 q.2.1 q.2.2) ?_
  intro p q hqp
  have h1 : ∀ᵐ x ∂μ, cross2 (unitDir p.2.1) (x - p.1) ≠ 0 := by
    rw [ae_iff]
    have hEq : {x : Fin 2 → ℝ | ¬ cross2 (unitDir p.2.1) (x - p.1) ≠ 0} =
        {x | cross2 (unitDir p.2.1) (x - p.1) = 0} := by ext x; simp
    rw [hEq]; exact hyperplaneNull2_cross2_unitDir hnull p.1 p.2.1
  have h2 : ∀ᵐ x ∂μ, cross2 (x - p.1) (unitDir (p.2.1 + p.2.2)) ≠ 0 := by
    rw [ae_iff]
    have hEq : {x : Fin 2 → ℝ | ¬ cross2 (x - p.1) (unitDir (p.2.1 + p.2.2)) ≠ 0} =
        {x | cross2 (x - p.1) (unitDir (p.2.1 + p.2.2)) = 0} := by ext x; simp
    rw [hEq]; exact hyperplaneNull2_cross2_unitDir_right hnull p.1 (p.2.1 + p.2.2)
  filter_upwards [h1.and h2] with x ⟨hx1, hx2⟩
  have hθ : Continuous (fun r : (Fin 2 → ℝ) × ℝ × ℝ => r.2.1) :=
    continuous_fst.comp continuous_snd
  have hφ : Continuous (fun r : (Fin 2 → ℝ) × ℝ × ℝ => r.2.2) :=
    continuous_snd.comp continuous_snd
  have hp0 : Continuous (fun r : (Fin 2 → ℝ) × ℝ × ℝ => x 0 - r.1 0) :=
    continuous_const.sub ((continuous_apply 0).comp continuous_fst)
  have hp1 : Continuous (fun r : (Fin 2 → ℝ) × ℝ × ℝ => x 1 - r.1 1) :=
    continuous_const.sub ((continuous_apply 1).comp continuous_fst)
  have ht1 : Filter.Tendsto (fun k => cross2 (unitDir (q k).2.1) (x - (q k).1))
      Filter.atTop (nhds (cross2 (unitDir p.2.1) (x - p.1))) := by
    have hc : Continuous (fun r : (Fin 2 → ℝ) × ℝ × ℝ => cross2 (unitDir r.2.1) (x - r.1)) := by
      unfold cross2; simp only [unitDir_zero, unitDir_one, Pi.sub_apply]
      exact ((Real.continuous_cos.comp hθ).mul hp1).sub ((Real.continuous_sin.comp hθ).mul hp0)
    exact hc.continuousAt.tendsto.comp hqp
  have ht2 : Filter.Tendsto (fun k => cross2 (x - (q k).1) (unitDir ((q k).2.1 + (q k).2.2)))
      Filter.atTop (nhds (cross2 (x - p.1) (unitDir (p.2.1 + p.2.2)))) := by
    have hc : Continuous (fun r : (Fin 2 → ℝ) × ℝ × ℝ =>
        cross2 (x - r.1) (unitDir (r.2.1 + r.2.2))) := by
      unfold cross2; simp only [unitDir_zero, unitDir_one, Pi.sub_apply]
      exact (hp0.mul (Real.continuous_sin.comp (hθ.add hφ))).sub
        (hp1.mul (Real.continuous_cos.comp (hθ.add hφ)))
    exact hc.continuousAt.tendsto.comp hqp
  have hev1 : ∀ᶠ k in Filter.atTop,
      (0 ≤ cross2 (unitDir (q k).2.1) (x - (q k).1)) ↔ (0 ≤ cross2 (unitDir p.2.1) (x - p.1)) := by
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · filter_upwards [ht1.eventually (isOpen_Iio (a := (0 : ℝ)).mem_nhds hlt)] with k hk
      have hk' : cross2 (unitDir (q k).2.1) (x - (q k).1) < 0 := hk
      constructor <;> intro h <;> linarith
    · filter_upwards [ht1.eventually (isOpen_Ioi (a := (0 : ℝ)).mem_nhds hgt)] with k hk
      have hk' : 0 < cross2 (unitDir (q k).2.1) (x - (q k).1) := hk
      constructor <;> intro _ <;> linarith
  have hev2 : ∀ᶠ k in Filter.atTop,
      (0 ≤ cross2 (x - (q k).1) (unitDir ((q k).2.1 + (q k).2.2))) ↔
        (0 ≤ cross2 (x - p.1) (unitDir (p.2.1 + p.2.2))) := by
    rcases lt_or_gt_of_ne hx2 with hlt | hgt
    · filter_upwards [ht2.eventually (isOpen_Iio (a := (0 : ℝ)).mem_nhds hlt)] with k hk
      have hk' : cross2 (x - (q k).1) (unitDir ((q k).2.1 + (q k).2.2)) < 0 := hk
      constructor <;> intro h <;> linarith
    · filter_upwards [ht2.eventually (isOpen_Ioi (a := (0 : ℝ)).mem_nhds hgt)] with k hk
      have hk' : 0 < cross2 (x - (q k).1) (unitDir ((q k).2.1 + (q k).2.2)) := hk
      constructor <;> intro _ <;> linarith
  filter_upwards [hev1.and hev2] with k ⟨h1k, h2k⟩
  simp only [upperWedge, Set.mem_ofPred_eq, h1k, h2k]

lemma continuous_measure_halfplane_comp {X : Type*} [TopologicalSpace X]
    (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] (hnull : HyperplaneNull2 μ)
    {fθ ft : X → ℝ} (hfθ : Continuous fθ) (hft : Continuous ft) :
    Continuous (fun x => (μ {y | dot2 (normalDir (fθ x)) y ≤ ft x}).toReal) :=
  ((continuous_measure_halfplane μ hnull).comp (hfθ.prodMk hft)).congr (fun _ => by
    dsimp only [Function.comp_apply])

lemma continuous_measure_upperWedge_comp {X : Type*} [TopologicalSpace X]
    (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] (hnull : HyperplaneNull2 μ)
    {fp : X → Fin 2 → ℝ} {fθ fφ : X → ℝ}
    (hfp : Continuous fp) (hfθ : Continuous fθ) (hfφ : Continuous fφ) :
    Continuous (fun x => (μ (upperWedge (fp x) (fθ x) (fφ x))).toReal) :=
  ((continuous_measure_upperWedge μ hnull).comp (hfp.prodMk (hfθ.prodMk hfφ))).congr (fun _ => by
    dsimp only [Function.comp_apply])

lemma upperWedge_subset_of_pos_le {p : Fin 2 → ℝ} {θ φ₁ φ₂ : ℝ}
    (h0 : 0 < φ₁) (h12 : φ₁ ≤ φ₂) (hpi : φ₂ ≤ Real.pi) :
    upperWedge p θ φ₁ ⊆ upperWedge p θ φ₂ := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rcases eq_or_lt_of_le hpi with rfl | h2pi
  · rw [unitDir_add_pi, cross2_neg_right, cross2_antisymm, neg_neg]
    exact hx.1
  · have hsin1 : 0 < Real.sin φ₁ := Real.sin_pos_of_pos_of_lt_pi h0 (lt_of_le_of_lt h12 h2pi)
    have hsin2 : 0 ≤ Real.sin φ₂ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h2pi.le
    have hsin12 : 0 ≤ Real.sin (φ₂ - φ₁) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hcr1 : cross2 (unitDir θ) (unitDir (θ + φ₁)) = Real.sin φ₁ := by
      rw [cross2_unitDir_unitDir]; ring_nf
    have hcr2 : cross2 (unitDir θ) (unitDir (θ + φ₂)) = Real.sin φ₂ := by
      rw [cross2_unitDir_unitDir]; ring_nf
    have hcr12 : cross2 (unitDir (θ + φ₁)) (unitDir (θ + φ₂)) = Real.sin (φ₂ - φ₁) := by
      rw [cross2_unitDir_unitDir]; ring_nf
    have hdec := cross2_decomp (unitDir θ) (unitDir (θ + φ₁)) (x - p)
    rw [hcr1] at hdec
    have hcross := congrArg (fun v => cross2 v (unitDir (θ + φ₂))) hdec
    rw [cross2_smul_left, cross2_add_left, cross2_smul_left, cross2_smul_left, hcr2, hcr12] at hcross
    have h1 : 0 ≤ cross2 (unitDir θ) (x - p) := hx.1
    have h2 : 0 ≤ cross2 (x - p) (unitDir (θ + φ₁)) := hx.2
    nlinarith

lemma upperWedge_zero_measure_zero {μ : Measure (Fin 2 → ℝ)} (hnull : HyperplaneNull2 μ)
    (p : Fin 2 → ℝ) (θ : ℝ) : μ (upperWedge p θ 0) = 0 := by
  have hsub : upperWedge p θ 0 ⊆ {x | cross2 (unitDir θ) (x - p) = 0} := by
    intro x hx
    have h1 : 0 ≤ cross2 (unitDir θ) (x - p) := hx.1
    have h2 : 0 ≤ cross2 (x - p) (unitDir (θ + 0)) := hx.2
    simp only [add_zero, cross2_antisymm (x - p) (unitDir θ)] at h2
    change cross2 (unitDir θ) (x - p) = 0
    linarith
  exact measure_mono_null hsub (hyperplaneNull2_cross2_unitDir hnull p θ)

lemma upperWedge_pi_eq_halfplane (p : Fin 2 → ℝ) (θ : ℝ) :
    upperWedge p θ Real.pi = {x | 0 ≤ cross2 (unitDir θ) (x - p)} := by
  ext x
  simp only [upperWedge, Set.mem_ofPred_eq, unitDir_add_pi, cross2_neg_right,
    cross2_antisymm (x - p) (unitDir θ), neg_neg, and_self]

lemma strictMonoOn_measure_upperWedge {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
    (hnull : HyperplaneNull2 μ)
    (hpos : ∀ U : Set (Fin 2 → ℝ), IsOpen U → U.Nonempty → 0 < μ U)
    (p : Fin 2 → ℝ) (θ : ℝ) :
    StrictMonoOn (fun φ => (μ (upperWedge p θ φ)).toReal) (Set.Icc 0 Real.pi) := by
  intro φ₁ h1 φ₂ h2 hlt
  have h10 : 0 ≤ φ₁ := h1.1
  have h2pi : φ₂ ≤ Real.pi := h2.2
  let U : Set (Fin 2 → ℝ) :=
    {x | 0 < cross2 (unitDir θ) (x - p)} ∩
    ({x | 0 < cross2 (x - p) (unitDir (θ + φ₂))} ∩
     {x | cross2 (x - p) (unitDir (θ + φ₁)) < 0})
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_cross2_const_left (unitDir θ) p)).inter
      ((isOpen_lt continuous_const (continuous_cross2_const_right p (unitDir (θ + φ₂)))).inter
        (isOpen_lt (continuous_cross2_const_right p (unitDir (θ + φ₁))) continuous_const))
  have hU_ne : U.Nonempty := by
    let ψ : ℝ := (φ₁ + φ₂) / 2
    refine ⟨p + unitDir (θ + ψ), ?_, ?_, ?_⟩
    · change 0 < cross2 (unitDir θ) (p + unitDir (θ + ψ) - p)
      rw [add_sub_cancel_left, cross2_unitDir_unitDir]
      have : θ + ψ - θ = ψ := by ring
      rw [this]
      exact Real.sin_pos_of_pos_of_lt_pi (by simp only [ψ]; linarith) (by simp only [ψ]; linarith)
    · change 0 < cross2 (p + unitDir (θ + ψ) - p) (unitDir (θ + φ₂))
      rw [add_sub_cancel_left, cross2_unitDir_unitDir]
      have : θ + φ₂ - (θ + ψ) = (φ₂ - φ₁) / 2 := by simp only [ψ]; ring
      rw [this]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · change cross2 (p + unitDir (θ + ψ) - p) (unitDir (θ + φ₁)) < 0
      rw [add_sub_cancel_left, cross2_unitDir_unitDir]
      have : θ + φ₁ - (θ + ψ) = -((φ₂ - φ₁) / 2) := by simp only [ψ]; ring
      rw [this, Real.sin_neg]
      have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (φ₂ - φ₁) / 2) (by linarith)
      linarith
  have hU_pos : 0 < (μ U).toReal := ENNReal.toReal_pos (hpos U hU_open hU_ne).ne' (measure_ne_top μ U)
  have hU_sub : U ⊆ upperWedge p θ φ₂ := fun x hx => ⟨hx.1.le, hx.2.1.le⟩
  have hU_disj : Disjoint U (upperWedge p θ φ₁) := Set.disjoint_left.mpr fun x hx1 hx2 => by
    have a : cross2 (x - p) (unitDir (θ + φ₁)) < 0 := hx1.2.2
    have b : 0 ≤ cross2 (x - p) (unitDir (θ + φ₁)) := hx2.2
    linarith
  dsimp only
  rcases eq_or_lt_of_le h10 with rfl | h1p
  · rw [upperWedge_zero_measure_zero hnull, ENNReal.toReal_zero]
    exact lt_of_lt_of_le hU_pos (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hU_sub))
  · have hsub12 : upperWedge p θ φ₁ ⊆ upperWedge p θ φ₂ :=
      upperWedge_subset_of_pos_le h1p hlt.le h2pi
    have hle : μ U + μ (upperWedge p θ φ₁) ≤ μ (upperWedge p θ φ₂) := by
      rw [← measure_union hU_disj (measurableSet_upperWedge p θ φ₁)]
      exact measure_mono (Set.union_subset hU_sub hsub12)
    have hleR := ENNReal.toReal_mono (measure_ne_top μ _) hle
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hleR
    linarith

lemma measure_upperWedge_compl_halfplane {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
    (hnull : HyperplaneNull2 μ) (θ t : ℝ) :
    (μ {x | dot2 (normalDir θ) x ≤ t}).toReal + (μ {x | t ≤ dot2 (normalDir θ) x}).toReal = 1 := by
  let A : Set (Fin 2 → ℝ) := {x | dot2 (normalDir θ) x ≤ t}
  let B : Set (Fin 2 → ℝ) := {x | t < dot2 (normalDir θ) x}
  let C : Set (Fin 2 → ℝ) := {x | t ≤ dot2 (normalDir θ) x}
  let L : Set (Fin 2 → ℝ) := {x | dot2 (normalDir θ) x = t}
  have hL0 : μ L = 0 := hyperplaneNull2_dot2_normalDir hnull θ t
  have hB_m : MeasurableSet B :=
    (isOpen_lt continuous_const (continuous_dot2_const_left (normalDir θ))).measurableSet
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x h1 h2 => by
    simp only [A, B, Set.mem_ofPred_eq] at h1 h2; linarith
  have hunion : A ∪ B = Set.univ := by
    ext x; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_or_gt _ _
  have hAB : μ A + μ B = 1 := by
    rw [← measure_union hdisj hB_m, hunion, measure_univ]
  have hBC : μ B = μ C := by
    refine le_antisymm (measure_mono fun x hx => le_of_lt (show t < dot2 (normalDir θ) x from hx)) ?_
    have hsub : C ⊆ B ∪ L := fun x hx => by
      rcases eq_or_lt_of_le (show t ≤ dot2 (normalDir θ) x from hx) with heq | hlt
      · exact Or.inr heq.symm
      · exact Or.inl hlt
    calc μ C ≤ μ (B ∪ L) := measure_mono hsub
      _ ≤ μ B + μ L := measure_union_le _ _
      _ = μ B := by rw [hL0, add_zero]
  rw [hBC] at hAB
  have := congrArg ENNReal.toReal hAB
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ENNReal.toReal_one] at this
  exact this

lemma strictMono_measure_halfplane {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
    (hpos : ∀ U : Set (Fin 2 → ℝ), IsOpen U → U.Nonempty → 0 < μ U) (θ : ℝ) :
    StrictMono (fun t : ℝ => (μ {x | dot2 (normalDir θ) x ≤ t}).toReal) := by
  intro t₁ t₂ hlt
  let U : Set (Fin 2 → ℝ) := {x | t₁ < dot2 (normalDir θ) x} ∩ {x | dot2 (normalDir θ) x < t₂}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_dot2_const_left (normalDir θ))).inter
      (isOpen_lt (continuous_dot2_const_left (normalDir θ)) continuous_const)
  have hU_ne : U.Nonempty := by
    refine ⟨((t₁ + t₂) / 2) • normalDir θ, ?_⟩
    have hnorm : dot2 (normalDir θ) (normalDir θ) = 1 := by
      simp only [dot2, normalDir_zero, normalDir_one]
      have := Real.sin_sq_add_cos_sq θ; nlinarith
    have hdot : dot2 (normalDir θ) (((t₁ + t₂) / 2) • normalDir θ) = (t₁ + t₂) / 2 := by
      simp only [dot2, Pi.smul_apply, smul_eq_mul]
      calc normalDir θ 0 * ((t₁ + t₂) / 2 * normalDir θ 0) +
              normalDir θ 1 * ((t₁ + t₂) / 2 * normalDir θ 1)
          = (t₁ + t₂) / 2 * dot2 (normalDir θ) (normalDir θ) := by simp only [dot2]; ring
        _ = (t₁ + t₂) / 2 := by rw [hnorm, mul_one]
    exact ⟨by change t₁ < dot2 (normalDir θ) (((t₁ + t₂) / 2) • normalDir θ); rw [hdot]; linarith,
           by change dot2 (normalDir θ) (((t₁ + t₂) / 2) • normalDir θ) < t₂; rw [hdot]; linarith⟩
  have hU_pos : 0 < (μ U).toReal := ENNReal.toReal_pos (hpos U hU_open hU_ne).ne' (measure_ne_top μ U)
  have hdisj : Disjoint U {x | dot2 (normalDir θ) x ≤ t₁} := Set.disjoint_left.mpr fun x h1 h2 => by
    have a : t₁ < dot2 (normalDir θ) x := h1.1
    have b : dot2 (normalDir θ) x ≤ t₁ := h2
    linarith
  have hsub : U ∪ {x | dot2 (normalDir θ) x ≤ t₁} ⊆ {x | dot2 (normalDir θ) x ≤ t₂} :=
    Set.union_subset (fun x hx => le_of_lt (show dot2 (normalDir θ) x < t₂ from hx.2))
      (fun x hx => le_trans (show dot2 (normalDir θ) x ≤ t₁ from hx) hlt.le)
  have hle : μ U + μ {x | dot2 (normalDir θ) x ≤ t₁} ≤ μ {x | dot2 (normalDir θ) x ≤ t₂} := by
    rw [← measure_union hdisj (measurableSet_halfplane θ t₁)]
    exact measure_mono hsub
  have hleR := ENNReal.toReal_mono (measure_ne_top μ _) hle
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hleR
  dsimp only; linarith

lemma exists_large_ball_measure {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ (μ {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 > R ^ 2}).toReal < ε := by
  let B : ℕ → Set (Fin 2 → ℝ) := fun n => {x | x 0 ^ 2 + x 1 ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2}
  have hmono : Monotone B := fun a b hab x hx => by
    have hab' : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hab 1
    have hsq : ((a + 1 : ℕ) : ℝ) ^ 2 ≤ ((b + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact le_trans (show x 0 ^ 2 + x 1 ^ 2 ≤ _ from hx) hsq
  have hunion : (⋃ n : ℕ, B n) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, Set.mem_ofPred_eq]
    let M := Nat.ceil (x 0 ^ 2 + x 1 ^ 2)
    refine ⟨M, ?_⟩
    have h1 : x 0 ^ 2 + x 1 ^ 2 ≤ (M : ℝ) := Nat.le_ceil _
    have h2 : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
      have hm : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      push_cast; nlinarith
    linarith
  have htend := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hunion, measure_univ] at htend
  have hlt : ENNReal.ofReal (1 - ε / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by linarith)
  have hev := (tendsto_order.mp htend).1 (ENNReal.ofReal (1 - ε / 2)) hlt
  rcases Filter.eventually_atTop.mp hev with ⟨n, hn⟩
  let R : ℝ := ((n + 1 : ℕ) : ℝ)
  have hR : 0 < R := by positivity
  have hB_ge : 1 - ε / 2 ≤ (μ (B n)).toReal := by
    have h1 := ENNReal.toReal_mono (measure_ne_top μ _) (hn n le_rfl).le
    by_cases h1e : 0 ≤ 1 - ε / 2
    · rwa [ENNReal.toReal_ofReal h1e] at h1
    · linarith [ENNReal.toReal_nonneg (a := μ (B n))]
  have hBm : MeasurableSet (B n) := by
    have hc : Continuous (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2) :=
      ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)
    exact (isClosed_le hc continuous_const).measurableSet
  have hcompl : {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 > R ^ 2} = (B n)ᶜ := by
    ext x; simp [B, R, not_le]
  have hadd := measure_add_measure_compl (μ := μ) hBm
  rw [measure_univ] at hadd
  have haddR := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ENNReal.toReal_one] at haddR
  refine ⟨R, hR, ?_⟩
  rw [hcompl]; linarith

lemma dot2_unit_normal_sq (θ : ℝ) (x : Fin 2 → ℝ) :
    (dot2 (unitDir θ) x) ^ 2 + (dot2 (normalDir θ) x) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp only [dot2, unitDir_zero, unitDir_one, normalDir_zero, normalDir_one]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc (Real.cos θ * x 0 + Real.sin θ * x 1) ^ 2 + (-Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2
      = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
    _ = x 0 ^ 2 + x 1 ^ 2 := by rw [hsc, one_mul]

lemma abs_dot2_le_of_sq_le {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) (x : Fin 2 → ℝ)
    (hx : x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2) :
    |dot2 (unitDir θ) x| ≤ R ∧ |dot2 (normalDir θ) x| ≤ R := by
  have hsq := dot2_unit_normal_sq θ x
  have h1 : (dot2 (unitDir θ) x) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (dot2 (normalDir θ) x)]
  have h2 : (dot2 (normalDir θ) x) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (dot2 (unitDir θ) x)]
  exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) hR),
         abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) hR)⟩

/-- Step 1 of continuous Ceder: unique continuous halving line offset h(θ). -/
lemma exists_halveOffset (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ]
    (hnull : HyperplaneNull2 μ)
    (hpos : ∀ U : Set (Fin 2 → ℝ), IsOpen U → U.Nonempty → 0 < μ U) :
    ∃ h : ℝ → ℝ,
      Continuous h ∧
      (∀ θ, (μ {x | dot2 (normalDir θ) x ≤ h θ}).toReal = 1 / 2) ∧
      (∀ θ, h (θ + Real.pi) = -h θ) := by
  obtain ⟨R₀, hR₀, htail⟩ := exists_large_ball_measure (μ := μ) (ε := 1 / 12) (by norm_num)
  have hex : ∀ θ : ℝ, ∃ t : ℝ, (μ {x | dot2 (normalDir θ) x ≤ t}).toReal = 1 / 2 := by
    intro θ
    have hcont : Continuous (fun t : ℝ => (μ {x | dot2 (normalDir θ) x ≤ t}).toReal) :=
      continuous_measure_halfplane_comp μ hnull (continuous_const (y := θ)) continuous_id'
    have hlo : (μ {x | dot2 (normalDir θ) x ≤ -(R₀ + 1)}).toReal < 1 / 2 := by
      have hsub : {x : Fin 2 → ℝ | dot2 (normalDir θ) x ≤ -(R₀ + 1)} ⊆
          {x | x 0 ^ 2 + x 1 ^ 2 > R₀ ^ 2} := by
        intro x hx; by_contra hle
        have hle' : x 0 ^ 2 + x 1 ^ 2 ≤ R₀ ^ 2 := by simpa only [Set.mem_ofPred_eq, not_lt] using hle
        have := (abs_le.mp (abs_dot2_le_of_sq_le hR₀.le θ x hle').2).1
        have hx' : dot2 (normalDir θ) x ≤ -(R₀ + 1) := hx
        linarith
      linarith [ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)]
    have hhi : 1 / 2 < (μ {x | dot2 (normalDir θ) x ≤ R₀ + 1}).toReal := by
      have hsub : {x : Fin 2 → ℝ | R₀ + 1 ≤ dot2 (normalDir θ) x} ⊆
          {x | x 0 ^ 2 + x 1 ^ 2 > R₀ ^ 2} := by
        intro x hx; by_contra hle
        have hle' : x 0 ^ 2 + x 1 ^ 2 ≤ R₀ ^ 2 := by simpa only [Set.mem_ofPred_eq, not_lt] using hle
        have := (abs_le.mp (abs_dot2_le_of_sq_le hR₀.le θ x hle').2).2
        have hx' : R₀ + 1 ≤ dot2 (normalDir θ) x := hx
        linarith
      have hle := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
      linarith [measure_upperWedge_compl_halfplane hnull θ (R₀ + 1)]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -(R₀ + 1) ≤ R₀ + 1)
      hcont.continuousOn ⟨hlo.le, hhi.le⟩
    exact ⟨t, ht⟩
  choose h hh_eq using hex
  have hh_cont : Continuous h :=
    continuous_unique_sol_real (F := fun θ t => (μ {x | dot2 (normalDir θ) x ≤ t}).toReal) h
      (fun t => continuous_measure_halfplane_comp μ hnull continuous_id' (continuous_const (y := t)))
      hh_eq (fun θ => strictMono_measure_halfplane hpos θ)
  have hh_pi : ∀ θ : ℝ, h (θ + Real.pi) = -h θ := by
    intro θ
    have h1 : (μ {x | dot2 (normalDir (θ + Real.pi)) x ≤ -h θ}).toReal = 1 / 2 := by
      have hEq : {x : Fin 2 → ℝ | dot2 (normalDir (θ + Real.pi)) x ≤ -h θ} =
          {x | h θ ≤ dot2 (normalDir θ) x} := by
        ext x; simp only [Set.mem_ofPred_eq, normalDir_add_pi, dot2, Pi.neg_apply]
        constructor <;> intro h' <;> linarith
      rw [hEq]
      linarith [measure_upperWedge_compl_halfplane hnull θ (h θ), hh_eq θ]
    exact (strictMono_measure_halfplane hpos (θ + Real.pi)).injective ((hh_eq _).trans h1.symm)
  exact ⟨h, hh_cont, hh_eq, hh_pi⟩

noncomputable def cederLinePt (h : ℝ → ℝ) (θ s : ℝ) : Fin 2 → ℝ :=
  h θ • normalDir θ + s • unitDir θ

lemma continuous_cederLinePt {h : ℝ → ℝ} (hh_cont : Continuous h) :
    Continuous (fun q : ℝ × ℝ => cederLinePt h q.1 q.2) :=
  ((hh_cont.comp continuous_fst).smul (continuous_normalDir.comp continuous_fst)).add
    (continuous_snd.smul (continuous_unitDir.comp continuous_fst))

lemma cederLinePt_pi {h : ℝ → ℝ} (hh_pi : ∀ θ, h (θ + Real.pi) = -h θ) (θ s : ℝ) :
    cederLinePt h (θ + Real.pi) (-s) = cederLinePt h θ s := by
  simp only [cederLinePt, hh_pi, normalDir_add_pi, unitDir_add_pi, neg_smul, smul_neg, neg_neg]

lemma measure_upperWedge_cederLinePt_pi {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
    (hnull : HyperplaneNull2 μ) {h : ℝ → ℝ}
    (hh_eq : ∀ θ, (μ {x | dot2 (normalDir θ) x ≤ h θ}).toReal = 1 / 2) (θ s : ℝ) :
    (μ (upperWedge (cederLinePt h θ s) θ Real.pi)).toReal = 1 / 2 := by
  rw [upperWedge_pi_eq_halfplane]
  have hEq : {x : Fin 2 → ℝ | 0 ≤ cross2 (unitDir θ) (x - cederLinePt h θ s)} =
      {x | h θ ≤ dot2 (normalDir θ) x} := by
    ext x
    have hcr : cross2 (unitDir θ) (x - cederLinePt h θ s) = dot2 (normalDir θ) x - h θ := by
      simp only [cross2, dot2, cederLinePt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        unitDir_zero, unitDir_one, normalDir_zero, normalDir_one]
      have hsc := Real.sin_sq_add_cos_sq θ
      calc Real.cos θ * (x 1 - (h θ * Real.cos θ + s * Real.sin θ)) -
              Real.sin θ * (x 0 - (h θ * -Real.sin θ + s * Real.cos θ))
          = -Real.sin θ * x 0 + Real.cos θ * x 1 - h θ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = -Real.sin θ * x 0 + Real.cos θ * x 1 - h θ := by rw [hsc, mul_one]
    simp only [Set.mem_ofPred_eq, hcr]; constructor <;> intro h' <;> linarith
  rw [hEq]
  linarith [measure_upperWedge_compl_halfplane hnull θ (h θ), hh_eq θ]

/-- Step 2 of continuous Ceder: unique continuous c-cutting angle α(θ, s) ∈ (0, π). -/
lemma exists_cutAngle (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ]
    (hnull : HyperplaneNull2 μ)
    (hpos : ∀ U : Set (Fin 2 → ℝ), IsOpen U → U.Nonempty → 0 < μ U)
    (h : ℝ → ℝ) (hh_cont : Continuous h)
    (hh_eq : ∀ θ, (μ {x | dot2 (normalDir θ) x ≤ h θ}).toReal = 1 / 2)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ∃ α : ℝ × ℝ → ℝ,
      Continuous α ∧
      (∀ q, α q ∈ Set.Ioo 0 Real.pi) ∧
      (∀ q, (μ (upperWedge (cederLinePt h q.1 q.2) q.1 (α q))).toReal = c) := by
  have hlinePt_cont := continuous_cederLinePt hh_cont
  have hupper_pi := measure_upperWedge_cederLinePt_pi hnull hh_eq
  let F (q : ℝ × ℝ) (φ : ℝ) : ℝ := (μ (upperWedge (cederLinePt h q.1 q.2) q.1 φ)).toReal
  have hF_phi : ∀ q : ℝ × ℝ, Continuous (F q) := fun q =>
    continuous_measure_upperWedge_comp μ hnull (continuous_const (y := cederLinePt h q.1 q.2))
      (continuous_const (y := q.1)) continuous_id'
  have hF_q : ∀ φ : ℝ, Continuous (fun q : ℝ × ℝ => F q φ) := fun φ =>
    continuous_measure_upperWedge_comp μ hnull hlinePt_cont continuous_fst
      (continuous_const (y := φ))
  have hex : ∀ q : ℝ × ℝ, ∃ φ ∈ Set.Icc 0 Real.pi, F q φ = c := by
    intro q
    have h0 : F q 0 = 0 := by
      dsimp only [F]; rw [upperWedge_zero_measure_zero hnull, ENNReal.toReal_zero]
    exact intermediate_value_Icc Real.pi_pos.le (hF_phi q).continuousOn
      (by rw [h0]; show c ∈ Set.Icc 0 (F q Real.pi); dsimp only [F]; rw [hupper_pi]; exact ⟨hc0.le, hc1.le⟩)
  choose α hα_mem hα_eq using hex
  have hα_cont : Continuous α :=
    continuous_unique_sol_Icc Real.pi_pos.le α (F := F)
      (fun φ _ => hF_q φ)
      hα_mem hα_eq (fun q => strictMonoOn_measure_upperWedge hnull hpos (cederLinePt h q.1 q.2) q.1)
  refine ⟨α, hα_cont, fun q => ⟨?_, ?_⟩, hα_eq⟩
  · refine lt_of_le_of_ne (hα_mem q).1 ?_
    intro h0; have := hα_eq q; dsimp only [F] at this
    rw [← h0, upperWedge_zero_measure_zero hnull, ENNReal.toReal_zero] at this
    linarith
  · refine lt_of_le_of_ne (hα_mem q).2 ?_
    intro hpi; have := hα_eq q; dsimp only [F] at this
    rw [hpi, hupper_pi] at this; linarith

/-- Step 3 of continuous Ceder: strict monotonicity and unique sliding position s*(θ). -/
lemma exists_slidePos (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ]
    (hnull : HyperplaneNull2 μ)
    (hpos : ∀ U : Set (Fin 2 → ℝ), IsOpen U → U.Nonempty → 0 < μ U)
    (h : ℝ → ℝ) (hh_cont : Continuous h)
    (hh_eq : ∀ θ, (μ {x | dot2 (normalDir θ) x ≤ h θ}).toReal = 1 / 2)
    (hh_pi : ∀ θ, h (θ + Real.pi) = -h θ)
    (α₁ : ℝ × ℝ → ℝ) (hα₁_cont : Continuous α₁)
    (hα₁_mem : ∀ q, α₁ q ∈ Set.Ioo 0 Real.pi)
    (hα₁_eq : ∀ q, (μ (upperWedge (cederLinePt h q.1 q.2) q.1 (α₁ q))).toReal = 1 / 6) :
    ∃ slidePos : ℝ → ℝ,
      Continuous slidePos ∧
      (∀ θ, (μ (upperWedge (cederLinePt h θ (slidePos θ)) (θ + Real.pi) (α₁ (θ, slidePos θ)))).toReal = 1 / 6) ∧
      (∀ θ, slidePos (θ + Real.pi) = -slidePos θ) := by
  let linePt := cederLinePt h
  obtain ⟨R₀, hR₀, htail⟩ := exists_large_ball_measure (μ := μ) (ε := 1 / 12) (by norm_num)
  have hlinePt_cont : Continuous (fun q : ℝ × ℝ => linePt q.1 q.2) := continuous_cederLinePt hh_cont
  have hlinePt_pi : ∀ θ s, linePt (θ + Real.pi) (-s) = linePt θ s := cederLinePt_pi hh_pi
  have hdot_linePt : ∀ (θ s : ℝ) (x : Fin 2 → ℝ),
      dot2 (unitDir θ) (x - linePt θ s) = dot2 (unitDir θ) x - s := by
    intro θ s x
    simp only [dot2, linePt, cederLinePt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      unitDir_zero, unitDir_one, normalDir_zero, normalDir_one]
    have hsc := Real.sin_sq_add_cos_sq θ
    calc Real.cos θ * (x 0 - (h θ * -Real.sin θ + s * Real.cos θ)) +
            Real.sin θ * (x 1 - (h θ * Real.cos θ + s * Real.sin θ))
        = Real.cos θ * x 0 + Real.sin θ * x 1 - s * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = Real.cos θ * x 0 + Real.sin θ * x 1 - s := by rw [hsc, mul_one]
  have hupper_pi : ∀ θ s, (μ (upperWedge (linePt θ s) θ Real.pi)).toReal = 1 / 2 :=
    measure_upperWedge_cederLinePt_pi hnull hh_eq
  let B1 (θ s : ℝ) : ℝ := (μ (upperWedge (linePt θ s) (θ + Real.pi) (α₁ (θ, s)))).toReal
  have hB1_cont : Continuous (fun q : ℝ × ℝ => B1 q.1 q.2) :=
    continuous_measure_upperWedge_comp μ hnull hlinePt_cont
      (continuous_fst.add continuous_const) hα₁_cont
  have hB1_mono : ∀ θ : ℝ, StrictMono (B1 θ) := by
    intro θ s₁ s₂ hs
    let p₁ := linePt θ s₁; let p₂ := linePt θ s₂
    let φ₁ := α₁ (θ, s₁); let φ₂ := α₁ (θ, s₂)
    have hφ₁0 : 0 < φ₁ := (hα₁_mem (θ, s₁)).1
    have hφ₁pi : φ₁ < Real.pi := (hα₁_mem (θ, s₁)).2
    have hφ₂0 : 0 < φ₂ := (hα₁_mem (θ, s₂)).1
    have hφ₂pi : φ₂ < Real.pi := (hα₁_mem (θ, s₂)).2
    have hp_diff : p₂ - p₁ = (s₂ - s₁) • unitDir θ := by
      ext j; simp only [p₁, p₂, linePt, cederLinePt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hφ_lt : φ₁ < φ₂ := by
      by_contra hle; push Not at hle
      have hsub : upperWedge p₂ θ φ₂ ⊆ upperWedge p₁ θ φ₁ := by
        intro x hx
        have hx1 : x ∈ upperWedge p₂ θ φ₁ := upperWedge_subset_of_pos_le hφ₂0 hle hφ₁pi.le hx
        have heq : x - p₁ = (x - p₂) + (s₂ - s₁) • unitDir θ := by
          ext j; have := congrFun hp_diff j
          simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; linarith
        refine ⟨?_, ?_⟩
        · rw [heq, cross2_add_right, cross2_smul_right, cross2_self, mul_zero, add_zero]
          exact hx1.1
        · rw [heq, cross2_add_left, cross2_smul_left, cross2_unitDir_unitDir]
          have hsin : 0 < Real.sin φ₁ := Real.sin_pos_of_pos_of_lt_pi hφ₁0 hφ₁pi
          have : θ + φ₁ - θ = φ₁ := by ring
          rw [this]; nlinarith [hx1.2]
      let U : Set (Fin 2 → ℝ) :=
        {x | 0 < cross2 (unitDir θ) (x - p₁)} ∩
        ({x | 0 < cross2 (x - p₁) (unitDir (θ + φ₁))} ∩
         {x | cross2 (x - p₂) (unitDir (θ + φ₁)) < 0})
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const (continuous_cross2_const_left (unitDir θ) p₁)).inter
          ((isOpen_lt continuous_const (continuous_cross2_const_right p₁ (unitDir (θ + φ₁)))).inter
            (isOpen_lt (continuous_cross2_const_right p₂ (unitDir (θ + φ₁))) continuous_const))
      have hU_ne : U.Nonempty := by
        let ε : ℝ := (s₂ - s₁) / 2
        refine ⟨p₁ + ε • unitDir θ + ε • unitDir (θ + φ₁), ?_, ?_, ?_⟩
        · change 0 < cross2 (unitDir θ) (p₁ + ε • unitDir θ + ε • unitDir (θ + φ₁) - p₁)
          have hsub' : p₁ + ε • unitDir θ + ε • unitDir (θ + φ₁) - p₁ =
              ε • unitDir θ + ε • unitDir (θ + φ₁) := by ext j; simp; ring
          rw [hsub', cross2_add_right, cross2_smul_right, cross2_smul_right, cross2_self,
            cross2_unitDir_unitDir, mul_zero, zero_add]
          have : θ + φ₁ - θ = φ₁ := by ring
          rw [this]; exact mul_pos (by simp only [ε]; linarith) (Real.sin_pos_of_pos_of_lt_pi hφ₁0 hφ₁pi)
        · change 0 < cross2 (p₁ + ε • unitDir θ + ε • unitDir (θ + φ₁) - p₁) (unitDir (θ + φ₁))
          have hsub' : p₁ + ε • unitDir θ + ε • unitDir (θ + φ₁) - p₁ =
              ε • unitDir θ + ε • unitDir (θ + φ₁) := by ext j; simp; ring
          rw [hsub', cross2_add_left, cross2_smul_left, cross2_smul_left, cross2_self,
            cross2_unitDir_unitDir, mul_zero, add_zero]
          have : θ + φ₁ - θ = φ₁ := by ring
          rw [this]; exact mul_pos (by simp only [ε]; linarith) (Real.sin_pos_of_pos_of_lt_pi hφ₁0 hφ₁pi)
        · change cross2 (p₁ + ε • unitDir θ + ε • unitDir (θ + φ₁) - p₂) (unitDir (θ + φ₁)) < 0
          have hsub' : p₁ + ε • unitDir θ + ε • unitDir (θ + φ₁) - p₂ =
              (-ε) • unitDir θ + ε • unitDir (θ + φ₁) := by
            ext j; have := congrFun hp_diff j
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ε] at this ⊢; linarith
          rw [hsub', cross2_add_left, cross2_smul_left, cross2_smul_left, cross2_self,
            cross2_unitDir_unitDir, mul_zero, add_zero]
          have : θ + φ₁ - θ = φ₁ := by ring
          rw [this]
          have hsin := Real.sin_pos_of_pos_of_lt_pi hφ₁0 hφ₁pi
          simp only [ε]; nlinarith
      have hU_sub : U ⊆ upperWedge p₁ θ φ₁ := fun x hx => ⟨hx.1.le, hx.2.1.le⟩
      have hU_disj : Disjoint U (upperWedge p₂ θ φ₂) := Set.disjoint_left.mpr fun x hxU hx2 => by
        have hx2' := upperWedge_subset_of_pos_le hφ₂0 hle hφ₁pi.le hx2
        have a : cross2 (x - p₂) (unitDir (θ + φ₁)) < 0 := hxU.2.2
        have b : 0 ≤ cross2 (x - p₂) (unitDir (θ + φ₁)) := hx2'.2
        linarith
      have hle_m : μ U + μ (upperWedge p₂ θ φ₂) ≤ μ (upperWedge p₁ θ φ₁) := by
        rw [← measure_union hU_disj (measurableSet_upperWedge p₂ θ φ₂)]
        exact measure_mono (Set.union_subset hU_sub hsub)
      have hleR := ENNReal.toReal_mono (measure_ne_top μ _) hle_m
      rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hleR
      have hU_pos : 0 < (μ U).toReal := ENNReal.toReal_pos (hpos U hU_open hU_ne).ne' (measure_ne_top μ U)
      linarith [hα₁_eq (θ, s₁), hα₁_eq (θ, s₂)]
    have hsub_lo : upperWedge p₁ (θ + Real.pi) φ₁ ⊆ upperWedge p₂ (θ + Real.pi) φ₂ := by
      intro x hx
      have hx2 : x ∈ upperWedge p₁ (θ + Real.pi) φ₂ :=
        upperWedge_subset_of_pos_le hφ₁0 hφ_lt.le hφ₂pi.le hx
      have heq : x - p₂ = (x - p₁) + (-(s₂ - s₁)) • unitDir θ := by
        ext j; have := congrFun hp_diff j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
      refine ⟨?_, ?_⟩
      · rw [heq, cross2_add_right, cross2_smul_right, unitDir_add_pi]
        simp only [cross2_neg_left, cross2_self, neg_zero, mul_zero, add_zero]
        have h1 := hx2.1; rw [unitDir_add_pi, cross2_neg_left] at h1; exact h1
      · rw [heq, cross2_add_left, cross2_smul_left, cross2_unitDir_unitDir]
        have hsin : Real.sin (θ + Real.pi + φ₂ - θ) = -Real.sin φ₂ := by
          have : θ + Real.pi + φ₂ - θ = φ₂ + Real.pi := by ring
          rw [this, Real.sin_add_pi]
        rw [hsin]
        have hsin2 := Real.sin_pos_of_pos_of_lt_pi hφ₂0 hφ₂pi
        nlinarith [hx2.2]
    let U : Set (Fin 2 → ℝ) :=
      {x | 0 < cross2 (unitDir (θ + Real.pi)) (x - p₂)} ∩
      ({x | 0 < cross2 (x - p₂) (unitDir (θ + Real.pi + φ₂))} ∩
       {x | cross2 (x - p₁) (unitDir (θ + Real.pi + φ₁)) < 0})
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (continuous_cross2_const_left (unitDir (θ + Real.pi)) p₂)).inter
        ((isOpen_lt continuous_const (continuous_cross2_const_right p₂ (unitDir (θ + Real.pi + φ₂)))).inter
          (isOpen_lt (continuous_cross2_const_right p₁ (unitDir (θ + Real.pi + φ₁))) continuous_const))
    have hU_ne : U.Nonempty := by
      let ψ : ℝ := (φ₁ + φ₂) / 2
      let ε : ℝ := (s₂ - s₁) * Real.sin φ₁ / 2
      have hε : 0 < ε := by
        have := Real.sin_pos_of_pos_of_lt_pi hφ₁0 hφ₁pi
        simp only [ε]; positivity
      refine ⟨p₂ + ε • unitDir (θ + Real.pi + ψ), ?_, ?_, ?_⟩
      · change 0 < cross2 (unitDir (θ + Real.pi)) (p₂ + ε • unitDir (θ + Real.pi + ψ) - p₂)
        rw [add_sub_cancel_left, cross2_smul_right, cross2_unitDir_unitDir]
        have : θ + Real.pi + ψ - (θ + Real.pi) = ψ := by ring
        rw [this]
        exact mul_pos hε (Real.sin_pos_of_pos_of_lt_pi (by simp only [ψ]; linarith) (by simp only [ψ]; linarith))
      · change 0 < cross2 (p₂ + ε • unitDir (θ + Real.pi + ψ) - p₂) (unitDir (θ + Real.pi + φ₂))
        rw [add_sub_cancel_left, cross2_smul_left, cross2_unitDir_unitDir]
        have : θ + Real.pi + φ₂ - (θ + Real.pi + ψ) = (φ₂ - φ₁) / 2 := by simp only [ψ]; ring
        rw [this]
        exact mul_pos hε (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      · change cross2 (p₂ + ε • unitDir (θ + Real.pi + ψ) - p₁) (unitDir (θ + Real.pi + φ₁)) < 0
        have hsub' : p₂ + ε • unitDir (θ + Real.pi + ψ) - p₁ =
            (s₂ - s₁) • unitDir θ + ε • unitDir (θ + Real.pi + ψ) := by
          ext j; have := congrFun hp_diff j
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
        rw [hsub', cross2_add_left, cross2_smul_left, cross2_smul_left,
          cross2_unitDir_unitDir, cross2_unitDir_unitDir]
        have h1 : Real.sin (θ + Real.pi + φ₁ - θ) = -Real.sin φ₁ := by
          have : θ + Real.pi + φ₁ - θ = φ₁ + Real.pi := by ring
          rw [this, Real.sin_add_pi]
        have h2 : Real.sin (θ + Real.pi + φ₁ - (θ + Real.pi + ψ)) = -Real.sin ((φ₂ - φ₁) / 2) := by
          have : θ + Real.pi + φ₁ - (θ + Real.pi + ψ) = -((φ₂ - φ₁) / 2) := by simp only [ψ]; ring
          rw [this, Real.sin_neg]
        rw [h1, h2]
        have hs1 := Real.sin_pos_of_pos_of_lt_pi hφ₁0 hφ₁pi
        have hs2 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (φ₂ - φ₁) / 2) (by linarith)
        nlinarith
    have hU_sub : U ⊆ upperWedge p₂ (θ + Real.pi) φ₂ := fun x hx => ⟨hx.1.le, hx.2.1.le⟩
    have hU_disj : Disjoint U (upperWedge p₁ (θ + Real.pi) φ₁) := Set.disjoint_left.mpr fun x hxU hx1 => by
      have a : cross2 (x - p₁) (unitDir (θ + Real.pi + φ₁)) < 0 := hxU.2.2
      have b : 0 ≤ cross2 (x - p₁) (unitDir (θ + Real.pi + φ₁)) := hx1.2
      linarith
    have hle_m : μ U + μ (upperWedge p₁ (θ + Real.pi) φ₁) ≤ μ (upperWedge p₂ (θ + Real.pi) φ₂) := by
      rw [← measure_union hU_disj (measurableSet_upperWedge p₁ (θ + Real.pi) φ₁)]
      exact measure_mono (Set.union_subset hU_sub hsub_lo)
    have hleR := ENNReal.toReal_mono (measure_ne_top μ _) hle_m
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hleR
    have hU_pos : 0 < (μ U).toReal := ENNReal.toReal_pos (hpos U hU_open hU_ne).ne' (measure_ne_top μ U)
    dsimp [B1]; linarith
  have hex_slide : ∀ θ : ℝ, ∃ s : ℝ, B1 θ s = 1 / 6 := by
    intro θ
    let S₀ : ℝ := R₀ + 1
    let Out : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 > R₀ ^ 2}
    have hpi2_eq : ∀ (p : Fin 2 → ℝ) (γ : ℝ),
        upperWedge p γ (Real.pi / 2) =
          {x | 0 ≤ cross2 (unitDir γ) (x - p) ∧ 0 ≤ dot2 (unitDir γ) (x - p)} := by
      intro p γ; ext x
      simp only [upperWedge, Set.mem_ofPred_eq]
      have hu : unitDir (γ + Real.pi / 2) = normalDir γ := by
        ext j; fin_cases j
        · show Real.cos (γ + Real.pi / 2) = -Real.sin γ; exact Real.cos_add_pi_div_two γ
        · show Real.sin (γ + Real.pi / 2) = Real.cos γ; exact Real.sin_add_pi_div_two γ
      have hcr : cross2 (x - p) (normalDir γ) = dot2 (unitDir γ) (x - p) := by
        simp only [cross2, dot2, normalDir_zero, normalDir_one, unitDir_zero, unitDir_one]; ring
      rw [hu, hcr]
    have hlo : B1 θ (-S₀) < 1 / 6 := by
      have hpi2_ge : 5 / 12 < (μ (upperWedge (linePt θ (-S₀)) θ (Real.pi / 2))).toReal := by
        have hsub : {x | 0 ≤ cross2 (unitDir θ) (x - linePt θ (-S₀))} ⊆
            upperWedge (linePt θ (-S₀)) θ (Real.pi / 2) ∪ Out := by
          intro x hx
          by_cases hxO : x ∈ Out
          · exact Or.inr hxO
          · left; rw [hpi2_eq]; refine ⟨hx, ?_⟩
            rw [hdot_linePt]
            have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ R₀ ^ 2 := by
              simp only [Out, Set.mem_ofPred_eq, not_lt] at hxO; exact hxO
            have := (abs_le.mp (abs_dot2_le_of_sq_le hR₀.le θ x hsq).1).1
            simp only [S₀]; linarith
        have hle := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
          ((measure_mono hsub).trans (measure_union_le _ _))
        rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hle
        rw [← upperWedge_pi_eq_halfplane, hupper_pi] at hle
        linarith
      have hα_lt : α₁ (θ, -S₀) < Real.pi / 2 := by
        by_contra hge; push Not at hge
        have hle := (strictMonoOn_measure_upperWedge hnull hpos (linePt θ (-S₀)) θ).monotoneOn
          ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨(hα₁_mem (θ, -S₀)).1.le, (hα₁_mem (θ, -S₀)).2.le⟩ hge
        rw [hα₁_eq (θ, -S₀)] at hle; linarith
      have hsub_out : upperWedge (linePt θ (-S₀)) (θ + Real.pi) (α₁ (θ, -S₀)) ⊆ Out := by
        intro x hx; by_contra hxO
        have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ R₀ ^ 2 := by
          simp only [Out, Set.mem_ofPred_eq, not_lt] at hxO; exact hxO
        have hx2 := upperWedge_subset_of_pos_le (hα₁_mem (θ, -S₀)).1 hα_lt.le
          (by linarith [Real.pi_pos]) hx
        rw [hpi2_eq] at hx2
        have hdot_le : dot2 (unitDir θ) (x - linePt θ (-S₀)) ≤ 0 := by
          have h2 := hx2.2; rw [unitDir_add_pi] at h2
          simp only [dot2, Pi.neg_apply] at h2 ⊢; linarith
        rw [hdot_linePt] at hdot_le
        have := (abs_le.mp (abs_dot2_le_of_sq_le hR₀.le θ x hsq).1).1
        simp only [S₀] at hdot_le; linarith
      have hle := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_out)
      dsimp [B1]; linarith
    have hhi : 1 / 6 < B1 θ S₀ := by
      have hpi2_lt : (μ (upperWedge (linePt θ S₀) θ (Real.pi / 2))).toReal < 1 / 12 := by
        have hsub : upperWedge (linePt θ S₀) θ (Real.pi / 2) ⊆ Out := by
          intro x hx; by_contra hxO
          have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ R₀ ^ 2 := by
            simp only [Out, Set.mem_ofPred_eq, not_lt] at hxO; exact hxO
          rw [hpi2_eq] at hx
          have h2 := hx.2; rw [hdot_linePt] at h2
          have := (abs_le.mp (abs_dot2_le_of_sq_le hR₀.le θ x hsq).1).2
          simp only [S₀] at h2; linarith
        exact lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)) htail
      have hα_gt : Real.pi / 2 < α₁ (θ, S₀) := by
        by_contra hle; push Not at hle
        have hle' := (strictMonoOn_measure_upperWedge hnull hpos (linePt θ S₀) θ).monotoneOn
          ⟨(hα₁_mem (θ, S₀)).1.le, (hα₁_mem (θ, S₀)).2.le⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
        rw [hα₁_eq (θ, S₀)] at hle'; linarith
      have hsub_lo : {x | 0 ≤ cross2 (unitDir (θ + Real.pi)) (x - linePt θ S₀)} ⊆
          upperWedge (linePt θ S₀) (θ + Real.pi) (α₁ (θ, S₀)) ∪ Out := by
        intro x hx
        by_cases hxO : x ∈ Out
        · exact Or.inr hxO
        · left
          have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ R₀ ^ 2 := by
            simp only [Out, Set.mem_ofPred_eq, not_lt] at hxO; exact hxO
          refine upperWedge_subset_of_pos_le (by positivity) hα_gt.le (hα₁_mem (θ, S₀)).2.le ?_
          rw [hpi2_eq]; refine ⟨hx, ?_⟩
          rw [unitDir_add_pi]
          have hdot : dot2 (unitDir θ) (x - linePt θ S₀) ≤ 0 := by
            rw [hdot_linePt]
            have := (abs_le.mp (abs_dot2_le_of_sq_le hR₀.le θ x hsq).1).2
            simp only [S₀]; linarith
          simp only [dot2, Pi.neg_apply] at hdot ⊢; linarith
      have hle := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
        ((measure_mono hsub_lo).trans (measure_union_le _ _))
      rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hle
      have hhalf_lo : (μ {x | 0 ≤ cross2 (unitDir (θ + Real.pi)) (x - linePt θ S₀)}).toReal = 1 / 2 := by
        rw [← hlinePt_pi θ S₀, ← upperWedge_pi_eq_halfplane, hupper_pi]
      rw [hhalf_lo] at hle
      dsimp [B1]; linarith
    have hcont : Continuous (B1 θ) :=
      (hB1_cont.comp ((continuous_const (y := θ)).prodMk continuous_id')).congr (fun _ => by
        dsimp only [Function.comp_apply])
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (by linarith : -S₀ ≤ S₀) hcont.continuousOn ⟨hlo.le, hhi.le⟩
    exact ⟨s, hs⟩
  choose slidePos hslide_eq using hex_slide
  have hslide_cont : Continuous slidePos :=
    continuous_unique_sol_real (F := B1) slidePos
      (fun s => (hB1_cont.comp (continuous_id'.prodMk (continuous_const (y := s)))).congr (fun _ => by
        dsimp only [Function.comp_apply]))
      hslide_eq hB1_mono
  have hslide_pi : ∀ θ : ℝ, slidePos (θ + Real.pi) = -slidePos θ := by
    intro θ
    let s₀ := slidePos θ
    have hα₁_sym : α₁ (θ + Real.pi, -s₀) = α₁ (θ, s₀) := by
      have h1 : (μ (upperWedge (linePt (θ + Real.pi) (-s₀)) (θ + Real.pi) (α₁ (θ, s₀)))).toReal = 1 / 6 := by
        rw [hlinePt_pi]; exact hslide_eq θ
      exact (strictMonoOn_measure_upperWedge hnull hpos _ _).injOn
        ⟨(hα₁_mem _).1.le, (hα₁_mem _).2.le⟩ ⟨(hα₁_mem _).1.le, (hα₁_mem _).2.le⟩
        ((hα₁_eq _).trans h1.symm)
    have hB1_sym : B1 (θ + Real.pi) (-s₀) = 1 / 6 := by
      dsimp [B1]
      rw [hlinePt_pi, hα₁_sym]
      have h2pi : upperWedge (linePt θ s₀) (θ + Real.pi + Real.pi) (α₁ (θ, s₀)) =
          upperWedge (linePt θ s₀) θ (α₁ (θ, s₀)) := by
        have hu1 : unitDir (θ + Real.pi + Real.pi) = unitDir θ := by
          rw [unitDir_add_pi, unitDir_add_pi, neg_neg]
        have hu2 : unitDir (θ + Real.pi + Real.pi + α₁ (θ, s₀)) = unitDir (θ + α₁ (θ, s₀)) := by
          have : θ + Real.pi + Real.pi + α₁ (θ, s₀) = (θ + α₁ (θ, s₀)) + Real.pi + Real.pi := by ring
          rw [this, unitDir_add_pi, unitDir_add_pi, neg_neg]
        ext x; simp only [upperWedge, Set.mem_ofPred_eq, hu1, hu2]
      rw [h2pi]; exact hα₁_eq (θ, s₀)
    exact (hB1_mono (θ + Real.pi)).injective ((hslide_eq (θ + Real.pi)).trans hB1_sym.symm)
  exact ⟨slidePos, hslide_cont, hslide_eq, hslide_pi⟩

/-- Continuous Ceder 6-Equipartition Theorem. -/
theorem continuous_ceder (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ]
    (hnull : HyperplaneNull2 μ)
    (hpos : ∀ U : Set (Fin 2 → ℝ), IsOpen U → U.Nonempty → 0 < μ U) :
    ∃ (p : Fin 2 → ℝ) (β : Fin 3 → ℝ),
      0 ≤ β 0 ∧ β 0 < β 1 ∧ β 1 < β 2 ∧ β 2 < β 0 + Real.pi ∧ β 0 ≤ Real.pi ∧
      ∀ i : Fin 6, (μ (sectorCone6 p β i)).toReal = 1 / 6 := by
  obtain ⟨h, hh_cont, hh_eq, hh_pi⟩ := exists_halveOffset μ hnull hpos
  let linePt := cederLinePt h
  have hlinePt_cont : Continuous (fun q : ℝ × ℝ => linePt q.1 q.2) := continuous_cederLinePt hh_cont
  have hlinePt_pi : ∀ θ s, linePt (θ + Real.pi) (-s) = linePt θ s := cederLinePt_pi hh_pi
  have hupper_pi : ∀ θ s, (μ (upperWedge (linePt θ s) θ Real.pi)).toReal = 1 / 2 :=
    measure_upperWedge_cederLinePt_pi hnull hh_eq
  obtain ⟨α₁, hα₁_cont, hα₁_mem, hα₁_eq⟩ :=
    exists_cutAngle μ hnull hpos h hh_cont hh_eq (1 / 6) (by norm_num) (by norm_num)
  obtain ⟨α₂, hα₂_cont, hα₂_mem, hα₂_eq⟩ :=
    exists_cutAngle μ hnull hpos h hh_cont hh_eq (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨slidePos, hslide_cont, hslide_eq, hslide_pi⟩ :=
    exists_slidePos μ hnull hpos h hh_cont hh_eq hh_pi α₁ hα₁_cont hα₁_mem hα₁_eq
  let g (θ : ℝ) : ℝ :=
    (μ (upperWedge (linePt θ (slidePos θ)) (θ + Real.pi) (α₂ (θ, slidePos θ)))).toReal - 1 / 3
  have hg_cont : Continuous g := by
    have hpair : Continuous (fun θ : ℝ => (θ, slidePos θ)) := continuous_id'.prodMk hslide_cont
    exact (continuous_measure_upperWedge_comp μ hnull (hlinePt_cont.comp hpair)
      (continuous_id'.add continuous_const) (hα₂_cont.comp hpair)).sub continuous_const
  have hg_opp : g 0 ≤ 0 ∧ 0 ≤ g Real.pi ∨ g Real.pi ≤ 0 ∧ 0 ≤ g 0 := by
    let p₀ := linePt 0 (slidePos 0)
    let φ₂ := α₂ (0, slidePos 0)
    let φ₂' := α₂ (Real.pi, slidePos Real.pi)
    have hp₀_eq : linePt Real.pi (slidePos Real.pi) = p₀ := by
      have : Real.pi = 0 + Real.pi := by ring
      rw [this, hslide_pi 0, hlinePt_pi 0 (slidePos 0)]
    have h2pi_eq : upperWedge p₀ (Real.pi + Real.pi) φ₂' = upperWedge p₀ 0 φ₂' := by
      have hu1 : unitDir (Real.pi + Real.pi) = unitDir 0 := by
        have : Real.pi + Real.pi = 0 + Real.pi + Real.pi := by ring
        rw [this, unitDir_add_pi, unitDir_add_pi, neg_neg]
      have hu2 : unitDir (Real.pi + Real.pi + φ₂') = unitDir (0 + φ₂') := by
        have : Real.pi + Real.pi + φ₂' = (0 + φ₂') + Real.pi + Real.pi := by ring
        rw [this, unitDir_add_pi, unitDir_add_pi, neg_neg]
      ext x; simp only [upperWedge, Set.mem_ofPred_eq, hu1, hu2]
    have hg0_eq : g 0 = (μ (upperWedge p₀ Real.pi φ₂)).toReal - 1 / 3 := by simp [g, p₀, φ₂]
    have hgpi_eq : g Real.pi = (μ (upperWedge p₀ 0 φ₂')).toReal - 1 / 3 := by
      simp only [g, hp₀_eq, φ₂', h2pi_eq]
    have hφ₂_val : (μ (upperWedge p₀ 0 φ₂)).toReal = 1 / 3 := hα₂_eq (0, slidePos 0)
    have hφ₂'_val : (μ (upperWedge p₀ Real.pi φ₂')).toReal = 1 / 3 := by
      have := hα₂_eq (Real.pi, slidePos Real.pi)
      dsimp only at this
      change (μ (upperWedge (linePt Real.pi (slidePos Real.pi)) Real.pi φ₂')).toReal = 1 / 3 at this
      rwa [hp₀_eq] at this
    by_cases h0 : 0 ≤ g 0
    · right; refine ⟨?_, h0⟩
      rw [hg0_eq] at h0
      have hφ_le : φ₂' ≤ φ₂ := by
        by_contra hgt; push Not at hgt
        have := strictMonoOn_measure_upperWedge hnull hpos p₀ Real.pi
          ⟨(hα₂_mem _).1.le, (hα₂_mem _).2.le⟩ ⟨(hα₂_mem _).1.le, (hα₂_mem _).2.le⟩ hgt
        linarith
      have hle_0 := (strictMonoOn_measure_upperWedge hnull hpos p₀ 0).monotoneOn
        ⟨(hα₂_mem _).1.le, (hα₂_mem _).2.le⟩ ⟨(hα₂_mem _).1.le, (hα₂_mem _).2.le⟩ hφ_le
      rw [hgpi_eq]; linarith
    · push Not at h0; left; refine ⟨h0.le, ?_⟩
      rw [hg0_eq] at h0
      have hφ_le : φ₂ ≤ φ₂' := by
        by_contra hgt; push Not at hgt
        have := strictMonoOn_measure_upperWedge hnull hpos p₀ Real.pi
          ⟨(hα₂_mem _).1.le, (hα₂_mem _).2.le⟩ ⟨(hα₂_mem _).1.le, (hα₂_mem _).2.le⟩ hgt
        linarith
      have hle_0 := (strictMonoOn_measure_upperWedge hnull hpos p₀ 0).monotoneOn
        ⟨(hα₂_mem _).1.le, (hα₂_mem _).2.le⟩ ⟨(hα₂_mem _).1.le, (hα₂_mem _).2.le⟩ hφ_le
      rw [hgpi_eq]; linarith
  have hex_zero : ∃ θ ∈ Set.Icc 0 Real.pi, g θ = 0 := by
    rcases hg_opp with h1 | h2
    · exact intermediate_value_Icc Real.pi_pos.le hg_cont.continuousOn h1
    · exact intermediate_value_Icc' Real.pi_pos.le hg_cont.continuousOn h2
  rcases hex_zero with ⟨θstar, hθ_mem, hg_zero⟩
  let pstar := linePt θstar (slidePos θstar)
  let a1 := α₁ (θstar, slidePos θstar)
  let a2 := α₂ (θstar, slidePos θstar)
  let β : Fin 3 → ℝ := fun k => match k.1 with | 0 => θstar | 1 => θstar + a1 | _ => θstar + a2
  have ha1_pos : 0 < a1 := (hα₁_mem (θstar, slidePos θstar)).1
  have ha12 : a1 < a2 := by
    by_contra hge; push Not at hge
    have hle := (strictMonoOn_measure_upperWedge hnull hpos pstar θstar).monotoneOn
      ⟨(hα₂_mem _).1.le, (hα₂_mem _).2.le⟩ ⟨(hα₁_mem _).1.le, (hα₁_mem _).2.le⟩ hge
    rw [hα₁_eq (θstar, slidePos θstar), hα₂_eq (θstar, slidePos θstar)] at hle; norm_num at hle
  have ha2_pi : a2 < Real.pi := (hα₂_mem (θstar, slidePos θstar)).2
  refine ⟨pstar, β, hθ_mem.1, by change θstar < θstar + a1; linarith,
    by change θstar + a1 < θstar + a2; linarith,
    by change θstar + a2 < θstar + Real.pi; linarith, hθ_mem.2, ?_⟩
  have hwedge_diff : ∀ (γ φ₁ φ₂ : ℝ), 0 < φ₁ → φ₁ < φ₂ → φ₂ ≤ Real.pi →
      (μ (closedCone pstar (γ + φ₁) (γ + φ₂))).toReal =
        (μ (upperWedge pstar γ φ₂)).toReal - (μ (upperWedge pstar γ φ₁)).toReal := by
    intro γ φ₁ φ₂ h0 h12 hpi
    have hcone_eq : closedCone pstar (γ + φ₁) (γ + φ₂) = upperWedge pstar (γ + φ₁) (φ₂ - φ₁) := by
      have : γ + φ₁ + (φ₂ - φ₁) = γ + φ₂ := by ring
      rw [← closedCone_eq_upperWedge (sub_pos.mpr h12) (by linarith), this]
    rw [hcone_eq]
    let A := upperWedge pstar γ φ₁
    let B := upperWedge pstar (γ + φ₁) (φ₂ - φ₁)
    let C := upperWedge pstar γ φ₂
    let L := {x : Fin 2 → ℝ | cross2 (unitDir (γ + φ₁)) (x - pstar) = 0}
    have hL0 : μ L = 0 := hyperplaneNull2_cross2_unitDir hnull pstar (γ + φ₁)
    have hA_sub : A ⊆ C := upperWedge_subset_of_pos_le h0 h12.le hpi
    have hB_sub : B ⊆ C := by
      intro x hx
      have hxC : x ∈ closedCone pstar (γ + φ₁) (γ + φ₂) := by rwa [hcone_eq]
      rcases hxC with ⟨r, ψ, hr, hlo, hhi, rfl⟩
      simp only [C, upperWedge, Set.mem_ofPred_eq, add_sub_cancel_left,
        cross2_smul_right, cross2_smul_left, cross2_unitDir_unitDir]
      refine ⟨mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)), ?_⟩
      rcases eq_or_lt_of_le hpi with rfl | h2pi
      · have : γ + Real.pi - ψ = Real.pi - (ψ - γ) := by ring
        rw [this, Real.sin_pi_sub]
        exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      · exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    have hunion : C ⊆ A ∪ B := by
      intro x hx
      by_cases hsign : 0 ≤ cross2 (x - pstar) (unitDir (γ + φ₁))
      · exact Or.inl ⟨hx.1, hsign⟩
      · right; push Not at hsign
        refine ⟨?_, ?_⟩
        · rw [cross2_antisymm]; linarith
        · have : γ + φ₁ + (φ₂ - φ₁) = γ + φ₂ := by ring
          rw [this]; exact hx.2
    have hinter : A ∩ B ⊆ L := by
      intro x ⟨hxA, hxB⟩
      have h1 : 0 ≤ cross2 (x - pstar) (unitDir (γ + φ₁)) := hxA.2
      have h2 : 0 ≤ cross2 (unitDir (γ + φ₁)) (x - pstar) := hxB.1
      rw [cross2_antisymm] at h1
      simp only [L, Set.mem_ofPred_eq]; linarith
    have hAB_eq : μ (A ∪ B) = μ C := le_antisymm (measure_mono (Set.union_subset hA_sub hB_sub))
      (measure_mono hunion)
    have hadd : μ A + μ B = μ C := by
      have h1 := measure_union_add_inter (μ := μ) A (measurableSet_upperWedge pstar (γ + φ₁) (φ₂ - φ₁))
      have h2 : μ (A ∩ B) = 0 := measure_mono_null hinter hL0
      rw [hAB_eq, h2, add_zero] at h1
      exact h1.symm
    have haddR := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at haddR
    linarith
  have hu1 : (μ (upperWedge pstar θstar a1)).toReal = 1 / 6 := hα₁_eq (θstar, slidePos θstar)
  have hu2 : (μ (upperWedge pstar θstar a2)).toReal = 1 / 3 := hα₂_eq (θstar, slidePos θstar)
  have hu3 : (μ (upperWedge pstar θstar Real.pi)).toReal = 1 / 2 := hupper_pi θstar (slidePos θstar)
  have hl1 : (μ (upperWedge pstar (θstar + Real.pi) a1)).toReal = 1 / 6 := hslide_eq θstar
  have hl2 : (μ (upperWedge pstar (θstar + Real.pi) a2)).toReal = 1 / 3 := by
    dsimp [g, pstar, a2] at hg_zero ⊢; linarith
  have hl3 : (μ (upperWedge pstar (θstar + Real.pi) Real.pi)).toReal = 1 / 2 := by
    have : pstar = linePt (θstar + Real.pi) (-slidePos θstar) := (hlinePt_pi θstar _).symm
    rw [this]; exact hupper_pi _ _
  intro i
  fin_cases i
  · show (μ (closedCone pstar θstar (θstar + a1))).toReal = 1 / 6
    rw [closedCone_eq_upperWedge ha1_pos (lt_trans ha12 ha2_pi), hu1]
  · show (μ (closedCone pstar (θstar + a1) (θstar + a2))).toReal = 1 / 6
    rw [hwedge_diff θstar a1 a2 ha1_pos ha12 ha2_pi.le, hu2, hu1]; norm_num
  · show (μ (closedCone pstar (θstar + a2) (θstar + Real.pi))).toReal = 1 / 6
    rw [hwedge_diff θstar a2 Real.pi (lt_trans ha1_pos ha12) ha2_pi le_rfl, hu3, hu2]; norm_num
  · dsimp only
    change (μ (closedCone pstar (θstar + Real.pi) ((θstar + a1) + Real.pi))).toReal = 1 / 6
    rw [add_right_comm θstar a1 Real.pi, closedCone_eq_upperWedge ha1_pos (lt_trans ha12 ha2_pi), hl1]
  · dsimp only
    change (μ (closedCone pstar ((θstar + a1) + Real.pi) ((θstar + a2) + Real.pi))).toReal = 1 / 6
    rw [add_right_comm θstar a1 Real.pi, add_right_comm θstar a2 Real.pi,
      hwedge_diff (θstar + Real.pi) a1 a2 ha1_pos ha12 ha2_pi.le, hl2, hl1]; norm_num
  · dsimp only
    change (μ (closedCone pstar ((θstar + a2) + Real.pi) (θstar + 2 * Real.pi))).toReal = 1 / 6
    have h2pi : θstar + 2 * Real.pi = (θstar + Real.pi) + Real.pi := by ring
    rw [add_right_comm θstar a2 Real.pi, h2pi,
      hwedge_diff (θstar + Real.pi) a2 Real.pi (lt_trans ha1_pos ha12) ha2_pi le_rfl, hl3, hl2]
    norm_num


/-! Part 4: Smooth Gaussian perturbation, compactness, Hall's Marriage, and Boros-Füredi (`claim_3`) -/

noncomputable def gauss1Dens (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t ^ 2) / Real.sqrt Real.pi)

lemma measurable_gauss1Dens : Measurable gauss1Dens :=
  ((Real.continuous_exp.comp (continuous_id'.pow 2).neg).div_const _).measurable.ennreal_ofReal

lemma lintegral_gauss1Dens : ∫⁻ t : ℝ, gauss1Dens t ∂volume = 1 := by
  have hint : Integrable (fun t : ℝ => Real.exp (-t ^ 2) / Real.sqrt Real.pi) volume := by
    have h1 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).div_const (Real.sqrt Real.pi)
    have hEq : (fun t : ℝ => Real.exp (-t ^ 2) / Real.sqrt Real.pi) =
        (fun t : ℝ => Real.exp (-(1 : ℝ) * t ^ 2) / Real.sqrt Real.pi) := by
      ext t; ring_nf
    rw [hEq]; exact h1
  have hnn : 0 ≤ᵐ[volume] fun t : ℝ => Real.exp (-t ^ 2) / Real.sqrt Real.pi :=
    Filter.Eventually.of_forall fun t => div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hval : ∫ t : ℝ, Real.exp (-t ^ 2) / Real.sqrt Real.pi = 1 := by
    rw [integral_div]
    have hEq : (fun t : ℝ => Real.exp (-t ^ 2)) = (fun t : ℝ => Real.exp (-(1 : ℝ) * t ^ 2)) := by
      ext t; ring_nf
    rw [hEq, integral_gaussian 1, div_one]
    exact div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc ∫⁻ t : ℝ, gauss1Dens t ∂volume
      = ENNReal.ofReal (∫ t : ℝ, Real.exp (-t ^ 2) / Real.sqrt Real.pi) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = 1 := by rw [hval, ENNReal.ofReal_one]

noncomputable def gauss2Dens (x : Fin 2 → ℝ) : ℝ≥0∞ :=
  gauss1Dens (x 0) * gauss1Dens (x 1)

lemma measurable_gauss2Dens : Measurable gauss2Dens :=
  (measurable_gauss1Dens.comp (measurable_pi_apply 0)).mul
    (measurable_gauss1Dens.comp (measurable_pi_apply 1))

noncomputable def gauss2 : Measure (Fin 2 → ℝ) :=
  (volume : Measure (Fin 2 → ℝ)).withDensity gauss2Dens

lemma gauss2_univ : gauss2 Set.univ = 1 := by
  rw [gauss2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hmp := volume_preserving_finTwoArrow ℝ
  have h1 := hmp.lintegral_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
    (fun p : ℝ × ℝ => gauss1Dens p.1 * gauss1Dens p.2)
  change ∫⁻ x : Fin 2 → ℝ, gauss2Dens x ∂volume =
      ∫⁻ p : ℝ × ℝ, gauss1Dens p.1 * gauss1Dens p.2 ∂volume at h1
  rw [h1]
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hvol, lintegral_prod_mul measurable_gauss1Dens.aemeasurable measurable_gauss1Dens.aemeasurable,
    lintegral_gauss1Dens, mul_one]

instance : IsProbabilityMeasure gauss2 := ⟨gauss2_univ⟩

lemma gauss2_open_pos (U : Set (Fin 2 → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) : 0 < gauss2 U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  let M : ℝ := ‖x‖ + r
  let c : ℝ := (Real.exp (-M ^ 2) / Real.sqrt Real.pi) * (Real.exp (-M ^ 2) / Real.sqrt Real.pi)
  have hc_pos : 0 < c := by
    have h1 : 0 < Real.exp (-M ^ 2) / Real.sqrt Real.pi :=
      div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr Real.pi_pos)
    exact mul_pos h1 h1
  have hle_ball : ENNReal.ofReal c * volume (Metric.ball x r) ≤ gauss2 (Metric.ball x r) := by
    rw [gauss2, withDensity_apply _ measurableSet_ball]
    calc ENNReal.ofReal c * volume (Metric.ball x r)
        = ∫⁻ _ in Metric.ball x r, ENNReal.ofReal c ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in Metric.ball x r, gauss2Dens y ∂volume := by
          refine setLIntegral_mono_ae measurable_gauss2Dens.aemeasurable ?_
          refine Filter.Eventually.of_forall fun y hy => ?_
          have hdist : ‖y - x‖ < r := by rwa [← dist_eq_norm]
          have hnorm : ‖y‖ ≤ M := by
            have := norm_le_norm_add_norm_sub' y x
            linarith
          have h0 : |y 0| ≤ M := le_trans (norm_le_pi_norm y 0) hnorm
          have h1 : |y 1| ≤ M := le_trans (norm_le_pi_norm y 1) hnorm
          have hsq0 : y 0 ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp h0]
          have hsq1 : y 1 ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp h1]
          have hd0 : Real.exp (-M ^ 2) / Real.sqrt Real.pi ≤ Real.exp (-y 0 ^ 2) / Real.sqrt Real.pi :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)
          have hd1 : Real.exp (-M ^ 2) / Real.sqrt Real.pi ≤ Real.exp (-y 1 ^ 2) / Real.sqrt Real.pi :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)
          have hnn0 : 0 ≤ Real.exp (-M ^ 2) / Real.sqrt Real.pi :=
            div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
          have hmul : c ≤ (Real.exp (-y 0 ^ 2) / Real.sqrt Real.pi) * (Real.exp (-y 1 ^ 2) / Real.sqrt Real.pi) :=
            mul_le_mul hd0 hd1 hnn0 (le_trans hnn0 hd0)
          calc ENNReal.ofReal c
              ≤ ENNReal.ofReal ((Real.exp (-y 0 ^ 2) / Real.sqrt Real.pi) *
                  (Real.exp (-y 1 ^ 2) / Real.sqrt Real.pi)) := ENNReal.ofReal_le_ofReal hmul
            _ = gauss2Dens y := by
                rw [ENNReal.ofReal_mul (le_trans hnn0 hd0)]; rfl
  have hpos_prod : 0 < ENNReal.ofReal c * volume (Metric.ball x r) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' (Metric.measure_ball_pos volume x hr).ne'
  exact lt_of_lt_of_le hpos_prod (le_trans hle_ball (measure_mono hsub))

lemma gauss2_hyperplaneNull2 : HyperplaneNull2 gauss2 := by
  intro f c hf
  have hac : gauss2 ≪ (volume : Measure (Fin 2 → ℝ)) := withDensity_absolutelyContinuous _ _
  refine hac ?_
  by_cases hne : ({x : Fin 2 → ℝ | f x = c}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀' : f x₀ = c := hx₀
    have hEq : {x : Fin 2 → ℝ | f x = c} = (fun y => (-x₀) + y) ⁻¹' (LinearMap.ker f : Set (Fin 2 → ℝ)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
        map_add, map_neg, hx₀']
      constructor <;> intro h <;> linarith
    have hker : LinearMap.ker f ≠ ⊤ := by
      intro htop
      exact hf (LinearMap.ext fun v => by
        have hv : v ∈ LinearMap.ker f := htop.symm ▸ Submodule.mem_top
        exact hv)
    rw [hEq, measure_preimage_add volume (-x₀) (LinearMap.ker f : Set (Fin 2 → ℝ))]
    exact Measure.addHaar_submodule volume (LinearMap.ker f) hker
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

noncomputable def scaledGauss (a : Fin 2 → ℝ) (K : ℕ) : Measure (Fin 2 → ℝ) :=
  gauss2.map (fun x => a + (1 / ((K + 1 : ℕ) : ℝ)) • x)

lemma measurable_scaleMap (a : Fin 2 → ℝ) (K : ℕ) :
    Measurable (fun x : Fin 2 → ℝ => a + (1 / ((K + 1 : ℕ) : ℝ)) • x) :=
  measurable_const.add (measurable_id.const_smul (1 / ((K + 1 : ℕ) : ℝ)))

lemma scaledGauss_univ (a : Fin 2 → ℝ) (K : ℕ) : scaledGauss a K Set.univ = 1 := by
  rw [scaledGauss, Measure.map_apply (measurable_scaleMap a K) MeasurableSet.univ,
    Set.preimage_univ, gauss2_univ]

lemma scaledGauss_hyperplaneNull2 (a : Fin 2 → ℝ) (K : ℕ) : HyperplaneNull2 (scaledGauss a K) := by
  intro f c hf
  have hmeas : MeasurableSet {y : Fin 2 → ℝ | f y = c} :=
    (isClosed_eq f.continuous_of_finiteDimensional continuous_const).measurableSet
  rw [scaledGauss, Measure.map_apply (measurable_scaleMap a K) hmeas]
  let s : ℝ := 1 / ((K + 1 : ℕ) : ℝ)
  have hs : s ≠ 0 := by positivity
  have hEq : (fun x : Fin 2 → ℝ => a + s • x) ⁻¹' {y | f y = c} = {x | f x = (c - f a) / s} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
    constructor
    · intro h; rw [eq_div_iff hs]; linarith
    · intro h; rw [eq_div_iff hs] at h; linarith
  rw [hEq]
  exact gauss2_hyperplaneNull2 f ((c - f a) / s) hf

lemma scaledGauss_compl_ball_eq (a : Fin 2 → ℝ) (K : ℕ) {δ : ℝ} (_hδ : 0 < δ) :
    scaledGauss a K (Metric.ball a δ)ᶜ = gauss2 {x : Fin 2 → ℝ | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖} := by
  rw [scaledGauss, Measure.map_apply (measurable_scaleMap a K) measurableSet_ball.compl]
  congr 1
  ext x
  have hK : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, not_lt, Set.mem_ofPred_eq, one_div,
    abs_of_pos (inv_pos.mpr hK)]
  rw [inv_mul_eq_div, le_div_iff₀ hK]

lemma tendsto_gauss2_tail {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun K : ℕ => (gauss2 {x : Fin 2 → ℝ | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖}).toReal)
      Filter.atTop (nhds 0) := by
  let S : ℕ → Set (Fin 2 → ℝ) := fun K => {x | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖}
  have hanti : Antitone S := by
    intro a b hab x hx
    have hle : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hab 1
    exact le_trans (mul_le_mul_of_nonneg_left hle hδ.le) hx
  have hmeas : ∀ K, NullMeasurableSet (S K) gauss2 := fun K =>
    (isClosed_le continuous_const continuous_norm).measurableSet.nullMeasurableSet
  have hinter : (⋂ K : ℕ, S K) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, S,
      Set.mem_ofPred_eq, not_le]
    let K := Nat.ceil (‖x‖ / δ)
    refine ⟨K, ?_⟩
    have h1 : ‖x‖ / δ ≤ (K : ℝ) := Nat.le_ceil _
    have h2 : ‖x‖ ≤ δ * (K : ℝ) := by rwa [div_le_iff₀' hδ] at h1
    push_cast; nlinarith
  have htend := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top gauss2 _⟩
  rw [hinter, measure_empty] at htend
  have hc := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp htend
  rw [ENNReal.toReal_zero] at hc
  exact hc.congr fun _ => rfl

lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (m : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, FunLike.coe_add, Pi.add_apply, ih]

noncomputable def pertMeas (P : Finset (Fin 2 → ℝ)) (K : ℕ) : Measure (Fin 2 → ℝ) :=
  ENNReal.ofReal (1 / ((K + 2 : ℕ) : ℝ)) • gauss2 +
    ENNReal.ofReal ((1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ)) • (∑ a ∈ P, scaledGauss a K)

lemma pertMeas_apply (P : Finset (Fin 2 → ℝ)) (K : ℕ) (A : Set (Fin 2 → ℝ)) :
    pertMeas P K A =
      ENNReal.ofReal (1 / ((K + 2 : ℕ) : ℝ)) * gauss2 A +
      ENNReal.ofReal ((1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ)) * (∑ a ∈ P, scaledGauss a K A) := by
  simp only [pertMeas, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    finset_sum_measure_apply]

lemma pertMeas_isProbabilityMeasure {P : Finset (Fin 2 → ℝ)} (hP : P.Nonempty) (K : ℕ) :
    IsProbabilityMeasure (pertMeas P K) := by
  constructor
  have hK2 : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hw0_le : 1 / ((K + 2 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hK2]; push_cast; linarith
  have hw1_nn : 0 ≤ (1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ) :=
    div_nonneg (sub_nonneg.mpr hw0_le) hPpos.le
  rw [pertMeas_apply, gauss2_univ, mul_one]
  simp only [scaledGauss_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hw1_nn, ← ENNReal.ofReal_add (by positivity)
    (mul_nonneg hw1_nn hPpos.le)]
  have hsum : 1 / ((K + 2 : ℕ) : ℝ) + (1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ) * (P.card : ℝ) = 1 := by
    rw [div_mul_cancel₀ _ hPpos.ne']; ring
  rw [hsum, ENNReal.ofReal_one]

lemma pertMeas_hyperplaneNull2 (P : Finset (Fin 2 → ℝ)) (K : ℕ) :
    HyperplaneNull2 (pertMeas P K) := by
  intro f c hf
  rw [pertMeas_apply, gauss2_hyperplaneNull2 f c hf, mul_zero, zero_add]
  have hsum0 : ∑ a ∈ P, scaledGauss a K {x | f x = c} = 0 :=
    Finset.sum_eq_zero fun a _ => scaledGauss_hyperplaneNull2 a K f c hf
  rw [hsum0, mul_zero]

lemma pertMeas_open_pos (P : Finset (Fin 2 → ℝ)) (K : ℕ) (U : Set (Fin 2 → ℝ))
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < pertMeas P K U := by
  have hw0 : 0 < ENNReal.ofReal (1 / ((K + 2 : ℕ) : ℝ)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have h1 : 0 < ENNReal.ofReal (1 / ((K + 2 : ℕ) : ℝ)) * gauss2 U :=
    ENNReal.mul_pos hw0.ne' (gauss2_open_pos U hU hne).ne'
  refine lt_of_lt_of_le h1 ?_
  rw [pertMeas_apply]
  exact le_self_add

/-- Any vector in a closed cone of opening `< π` whose boundary rays have nonneg dot product
    with `w` also has nonneg dot product with `w`. -/
lemma closedCone_subset_dot2_nonneg {p w : Fin 2 → ℝ} {α γ : ℝ}
    (hαγ : 0 < γ - α) (hpi : γ - α < Real.pi)
    (h1 : 0 ≤ dot2 w (unitDir α)) (h2 : 0 ≤ dot2 w (unitDir γ)) :
    closedCone p α γ ⊆ {x | 0 ≤ dot2 w (x - p)} := by
  intro x hx
  rcases hx with ⟨r, θ, hr, hlo, hhi, rfl⟩
  simp only [Set.mem_ofPred_eq, add_sub_cancel_left, dot2, Pi.smul_apply, smul_eq_mul]
  have hdec := cross2_decomp (unitDir α) (unitDir γ) (unitDir θ)
  rw [cross2_unitDir_unitDir, cross2_unitDir_unitDir, cross2_unitDir_unitDir] at hdec
  have h0 := congrFun hdec 0
  have h1c := congrFun hdec 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1c
  have hsin_pos : 0 < Real.sin (γ - α) := Real.sin_pos_of_pos_of_lt_pi hαγ hpi
  have hsin1 : 0 ≤ Real.sin (γ - θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin2 : 0 ≤ Real.sin (θ - α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcomb : Real.sin (γ - α) * (w 0 * unitDir θ 0 + w 1 * unitDir θ 1) =
      Real.sin (γ - θ) * dot2 w (unitDir α) + Real.sin (θ - α) * dot2 w (unitDir γ) := by
    simp only [dot2]
    calc Real.sin (γ - α) * (w 0 * unitDir θ 0 + w 1 * unitDir θ 1)
        = w 0 * (Real.sin (γ - α) * unitDir θ 0) + w 1 * (Real.sin (γ - α) * unitDir θ 1) := by ring
      _ = w 0 * (Real.sin (γ - θ) * unitDir α 0 + Real.sin (θ - α) * unitDir γ 0) +
            w 1 * (Real.sin (γ - θ) * unitDir α 1 + Real.sin (θ - α) * unitDir γ 1) := by
          rw [h0, h1c]
      _ = Real.sin (γ - θ) * (w 0 * unitDir α 0 + w 1 * unitDir α 1) +
            Real.sin (θ - α) * (w 0 * unitDir γ 0 + w 1 * unitDir γ 1) := by ring
  have hdot_nn : 0 ≤ w 0 * unitDir θ 0 + w 1 * unitDir θ 1 := by nlinarith
  have : w 0 * (r * unitDir θ 0) + w 1 * (r * unitDir θ 1) =
      r * (w 0 * unitDir θ 0 + w 1 * unitDir θ 1) := by ring
  rw [this]
  exact mul_nonneg hr hdot_nn

/-- Among 6 sectors formed by 3 distinct concurrent lines through `p`, at least one sector lies
    entirely in the closed half-plane `{x | 0 ≤ dot2 w (x - p)}`. -/
lemma exists_sectorCone6_subset_halfplane (p w : Fin 2 → ℝ) {β : Fin 3 → ℝ}
    (h01 : β 0 < β 1) (h12 : β 1 < β 2) (h20 : β 2 < β 0 + Real.pi) :
    ∃ i : Fin 6, sectorCone6 p β i ⊆ {x | 0 ≤ dot2 w (x - p)} := by
  let d0 := dot2 w (unitDir (β 0))
  let d1 := dot2 w (unitDir (β 1))
  let d2 := dot2 w (unitDir (β 2))
  have hdot_neg : ∀ θ, dot2 w (unitDir (θ + Real.pi)) = -dot2 w (unitDir θ) := fun θ => by
    rw [unitDir_add_pi]; simp only [dot2, Pi.neg_apply]; ring
  have hdot_2pi : dot2 w (unitDir (β 0 + 2 * Real.pi)) = d0 := by
    have : β 0 + 2 * Real.pi = (β 0 + Real.pi) + Real.pi := by ring
    rw [this, hdot_neg, hdot_neg, neg_neg]
  have hrel : Real.sin (β 2 - β 0) * d1 =
      Real.sin (β 2 - β 1) * d0 + Real.sin (β 1 - β 0) * d2 := by
    have hdec := cross2_decomp (unitDir (β 0)) (unitDir (β 2)) (unitDir (β 1))
    rw [cross2_unitDir_unitDir, cross2_unitDir_unitDir, cross2_unitDir_unitDir] at hdec
    have h0 := congrFun hdec 0
    have h1 := congrFun hdec 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    simp only [d0, d1, d2, dot2]
    calc Real.sin (β 2 - β 0) * (w 0 * unitDir (β 1) 0 + w 1 * unitDir (β 1) 1)
        = w 0 * (Real.sin (β 2 - β 0) * unitDir (β 1) 0) +
            w 1 * (Real.sin (β 2 - β 0) * unitDir (β 1) 1) := by ring
      _ = w 0 * (Real.sin (β 2 - β 1) * unitDir (β 0) 0 + Real.sin (β 1 - β 0) * unitDir (β 2) 0) +
            w 1 * (Real.sin (β 2 - β 1) * unitDir (β 0) 1 + Real.sin (β 1 - β 0) * unitDir (β 2) 1) := by
          rw [h0, h1]
      _ = Real.sin (β 2 - β 1) * (w 0 * unitDir (β 0) 0 + w 1 * unitDir (β 0) 1) +
            Real.sin (β 1 - β 0) * (w 0 * unitDir (β 2) 0 + w 1 * unitDir (β 2) 1) := by ring
  have hs02 : 0 < Real.sin (β 2 - β 0) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs12 : 0 < Real.sin (β 2 - β 1) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs01 : 0 < Real.sin (β 1 - β 0) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  by_cases hd0 : 0 ≤ d0
  · by_cases hd1 : 0 ≤ d1
    · exact ⟨0, by change closedCone p (β 0) (β 1) ⊆ _; exact closedCone_subset_dot2_nonneg (by linarith) (by linarith) hd0 hd1⟩
    · push Not at hd1
      have hd2 : d2 ≤ 0 := by nlinarith
      exact ⟨5, closedCone_subset_dot2_nonneg
        (by change 0 < (β 0 + 2 * Real.pi) - (β 2 + Real.pi); linarith)
        (by change (β 0 + 2 * Real.pi) - (β 2 + Real.pi) < Real.pi; linarith)
        (by change 0 ≤ dot2 w (unitDir (β 2 + Real.pi)); rw [hdot_neg]; linarith)
        (by change 0 ≤ dot2 w (unitDir (β 0 + 2 * Real.pi)); rw [hdot_2pi]; exact hd0)⟩
  · push Not at hd0
    by_cases hd1 : d1 ≤ 0
    · exact ⟨3, closedCone_subset_dot2_nonneg
        (by change 0 < (β 1 + Real.pi) - (β 0 + Real.pi); linarith)
        (by change (β 1 + Real.pi) - (β 0 + Real.pi) < Real.pi; linarith)
        (by change 0 ≤ dot2 w (unitDir (β 0 + Real.pi)); rw [hdot_neg]; linarith)
        (by change 0 ≤ dot2 w (unitDir (β 1 + Real.pi)); rw [hdot_neg]; linarith)⟩
    · push Not at hd1
      have hd2 : 0 ≤ d2 := by nlinarith
      exact ⟨1, by change closedCone p (β 1) (β 2) ⊆ _; exact closedCone_subset_dot2_nonneg (by linarith) (by linarith) hd1.le hd2⟩

/-- Closed-graph upper semicontinuity of `closedCone`. -/
lemma closedCone_eventually_disjoint_ball
    {p_seq : ℕ → Fin 2 → ℝ} {α_seq γ_seq : ℕ → ℝ} {p : Fin 2 → ℝ} {α γ : ℝ}
    (hp : Filter.Tendsto p_seq Filter.atTop (nhds p))
    (hα : Filter.Tendsto α_seq Filter.atTop (nhds α))
    (hγ : Filter.Tendsto γ_seq Filter.atTop (nhds γ))
    {a : Fin 2 → ℝ} (ha : a ∉ closedCone p α γ) :
    ∃ δ > 0, ∀ᶠ k in Filter.atTop,
      Disjoint (Metric.ball a δ) (closedCone (p_seq k) (α_seq k) (γ_seq k)) := by
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ k ≥ n, ∃ y ∈ Metric.ball a (1 / ((n + 1 : ℕ) : ℝ)),
      y ∈ closedCone (p_seq k) (α_seq k) (γ_seq k) := by
    intro n
    have hnot := hno (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
    obtain ⟨k, hkn, hndisj⟩ := Filter.frequently_atTop.mp hnot n
    rw [Set.not_disjoint_iff] at hndisj
    rcases hndisj with ⟨y, hy1, hy2⟩
    exact ⟨k, hkn, y, hy1, hy2⟩
  choose k hk_ge y hy_ball hy_cone using hex
  choose r θ hr hθ_lo hθ_hi hy_eq using hy_cone
  have hk_top : Filter.Tendsto k Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hk_ge Filter.tendsto_id
  have hp' : Filter.Tendsto (fun n => p_seq (k n)) Filter.atTop (nhds p) := hp.comp hk_top
  have hα' : Filter.Tendsto (fun n => α_seq (k n)) Filter.atTop (nhds α) := hα.comp hk_top
  have hγ' : Filter.Tendsto (fun n => γ_seq (k n)) Filter.atTop (nhds γ) := hγ.comp hk_top
  have hy_tend : Filter.Tendsto y Filter.atTop (nhds a) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (1 / ε), fun n hn => ?_⟩
    have h1 : 1 / ((n + 1 : ℕ) : ℝ) < ε := by
      have hceil : 1 / ε ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hpos]
      have hmul : 1 ≤ ε * (n : ℝ) := by rwa [div_le_iff₀' hε] at hceil
      push_cast; nlinarith
    exact lt_trans (Metric.mem_ball.mp (hy_ball n)) h1
  have hr_eq : ∀ n, r n = Real.sqrt ((y n 0 - p_seq (k n) 0) ^ 2 + (y n 1 - p_seq (k n) 1) ^ 2) := by
    intro n
    have h0 : y n 0 - p_seq (k n) 0 = r n * Real.cos (θ n) := by
      have := congrFun (hy_eq n) 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitDir_zero] at this; linarith
    have h1 : y n 1 - p_seq (k n) 1 = r n * Real.sin (θ n) := by
      have := congrFun (hy_eq n) 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitDir_one] at this; linarith
    rw [h0, h1]
    have hsq : (r n * Real.cos (θ n)) ^ 2 + (r n * Real.sin (θ n)) ^ 2 = (r n) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (θ n)
      calc (r n * Real.cos (θ n)) ^ 2 + (r n * Real.sin (θ n)) ^ 2
          = (r n) ^ 2 * (Real.sin (θ n) ^ 2 + Real.cos (θ n) ^ 2) := by ring
        _ = (r n) ^ 2 := by rw [this, mul_one]
    rw [hsq, Real.sqrt_sq (hr n)]
  let r_lim : ℝ := Real.sqrt ((a 0 - p 0) ^ 2 + (a 1 - p 1) ^ 2)
  have hr_tend : Filter.Tendsto r Filter.atTop (nhds r_lim) := by
    have hc : Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        Real.sqrt ((q.1 0 - q.2 0) ^ 2 + (q.1 1 - q.2 1) ^ 2)) :=
      Real.continuous_sqrt.comp
        (((((continuous_apply 0).comp continuous_fst).sub ((continuous_apply 0).comp continuous_snd)).pow 2).add
         ((((continuous_apply 1).comp continuous_fst).sub ((continuous_apply 1).comp continuous_snd)).pow 2))
    have hcomp := (hc.continuousAt.tendsto.comp (hy_tend.prodMk_nhds hp'))
    exact hcomp.congr (fun n => (hr_eq n).symm)
  have hθ_ev : ∀ᶠ n in Filter.atTop, θ n ∈ Set.Icc (α - 1) (γ + 1) := by
    have h1 := hα'.eventually (isOpen_Ioi (a := α - 1).mem_nhds (by change α - 1 < α; linarith))
    have h2 := hγ'.eventually (isOpen_Iio (a := γ + 1).mem_nhds (by change γ < γ + 1; linarith))
    filter_upwards [h1, h2] with n h1n h2n
    exact ⟨le_trans (le_of_lt h1n) (hθ_lo n), le_trans (hθ_hi n) (le_of_lt h2n)⟩
  rcases Filter.eventually_atTop.mp hθ_ev with ⟨N₀, hN₀⟩
  obtain ⟨θ_lim, _, ψ, hψ_mono, hθ_tend⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun m => θ (m + N₀)) (fun m => hN₀ (m + N₀) (Nat.le_add_left N₀ m))
  have hshift : Filter.Tendsto (fun j => ψ j + N₀) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun j => Nat.le_add_right (ψ j) N₀) hψ_mono.tendsto_atTop
  have hθ_lo_lim : α ≤ θ_lim :=
    le_of_tendsto_of_tendsto (hα'.comp hshift) hθ_tend
      (Filter.Eventually.of_forall fun j => hθ_lo (ψ j + N₀))
  have hθ_hi_lim : θ_lim ≤ γ :=
    le_of_tendsto_of_tendsto hθ_tend (hγ'.comp hshift)
      (Filter.Eventually.of_forall fun j => hθ_hi (ψ j + N₀))
  have hy_lim1 : Filter.Tendsto (fun j => y (ψ j + N₀)) Filter.atTop (nhds a) :=
    hy_tend.comp hshift
  have hy_lim2 : Filter.Tendsto (fun j => y (ψ j + N₀)) Filter.atTop
      (nhds (p + r_lim • unitDir θ_lim)) := by
    have h1 := (hp'.comp hshift).add
      ((hr_tend.comp hshift).smul (continuous_unitDir.continuousAt.tendsto.comp hθ_tend))
    exact h1.congr (fun j => (hy_eq (ψ j + N₀)).symm)
  have ha_eq : a = p + r_lim • unitDir θ_lim := tendsto_nhds_unique hy_lim1 hy_lim2
  exact ha ⟨r_lim, θ_lim, Real.sqrt_nonneg _, hθ_lo_lim, hθ_hi_lim, ha_eq⟩

/-- Pairwise intersections of the 6 closed sectors lie in the 3 boundary lines, hence have
    measure `0` under any hyperplane-null measure. -/
lemma measure_biUnion_sectorCone6_eq {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
    (hnull : HyperplaneNull2 μ) {p : Fin 2 → ℝ} {β : Fin 3 → ℝ}
    (h01 : β 0 < β 1) (h12 : β 1 < β 2) (h20 : β 2 < β 0 + Real.pi)
    (heq : ∀ i : Fin 6, (μ (sectorCone6 p β i)).toReal = 1 / 6)
    (I : Finset (Fin 6)) :
    (μ (⋃ i ∈ I, sectorCone6 p β i)).toReal = (I.card : ℝ) / 6 := by
  have hmeas_i : ∀ i : Fin 6, MeasurableSet (sectorCone6 p β i) := by
    intro i
    have hgap0 : 0 < ang6End β i - ang6 β i := by
      fin_cases i <;> simp only [ang6, ang6End] <;> linarith
    have hgap_pi : ang6End β i - ang6 β i < Real.pi := by
      fin_cases i <;> simp only [ang6, ang6End] <;> linarith
    have hEq : sectorCone6 p β i = upperWedge p (ang6 β i) (ang6End β i - ang6 β i) := by
      simp only [sectorCone6]
      have : ang6 β i + (ang6End β i - ang6 β i) = ang6End β i := by ring
      rw [← closedCone_eq_upperWedge hgap0 hgap_pi, this]
    rw [hEq]; exact measurableSet_upperWedge _ _ _
  let L : Set (Fin 2 → ℝ) :=
    {x | cross2 (unitDir (β 0)) (x - p) = 0} ∪
    ({x | cross2 (unitDir (β 1)) (x - p) = 0} ∪
     {x | cross2 (unitDir (β 2)) (x - p) = 0})
  have hL0 : μ L = 0 := by
    refine le_antisymm ?_ zero_le
    calc μ L
        ≤ μ {x | cross2 (unitDir (β 0)) (x - p) = 0} +
            (μ {x | cross2 (unitDir (β 1)) (x - p) = 0} +
             μ {x | cross2 (unitDir (β 2)) (x - p) = 0}) :=
          (measure_union_le _ _).trans (add_le_add (le_refl _) (measure_union_le _ _))
      _ = 0 := by
          rw [hyperplaneNull2_cross2_unitDir hnull p (β 0),
              hyperplaneNull2_cross2_unitDir hnull p (β 1),
              hyperplaneNull2_cross2_unitDir hnull p (β 2)]
          simp
  have hinter_sub : ∀ i j : Fin 6, i ≠ j → sectorCone6 p β i ∩ sectorCone6 p β j ⊆ L := by
    intro i j hij x ⟨hxi, hxj⟩
    rcases hxi with ⟨r₁, θ₁, hr₁, hlo₁, hhi₁, hx₁⟩
    rcases hxj with ⟨r₂, θ₂, hr₂, hlo₂, hhi₂, hx₂⟩
    by_cases hr₁0 : r₁ = 0
    · left; subst hr₁0; rw [zero_smul, add_zero] at hx₁; subst hx₁
      simp only [Set.mem_ofPred_eq, sub_self, cross2, Pi.zero_apply]; ring
    by_cases hr₂0 : r₂ = 0
    · left; subst hr₂0; rw [zero_smul, add_zero] at hx₂; subst hx₂
      simp only [Set.mem_ofPred_eq, sub_self, cross2, Pi.zero_apply]; ring
    have hr₁p : 0 < r₁ := lt_of_le_of_ne hr₁ (Ne.symm hr₁0)
    have hr₂p : 0 < r₂ := lt_of_le_of_ne hr₂ (Ne.symm hr₂0)
    have hdiff : r₁ • unitDir θ₁ = r₂ • unitDir θ₂ := by
      have h := hx₁.symm.trans hx₂
      ext m; have := congrFun h m; simp only [Pi.add_apply] at this; linarith
    have hr_eq : r₁ = r₂ := by
      have h0 := congrFun hdiff 0; have h1 := congrFun hdiff 1
      simp only [Pi.smul_apply, smul_eq_mul, unitDir_zero, unitDir_one] at h0 h1
      have hsq : r₁ ^ 2 = r₂ ^ 2 := by
        have hs1 := Real.sin_sq_add_cos_sq θ₁
        have hs2 := Real.sin_sq_add_cos_sq θ₂
        calc r₁ ^ 2 = (r₁ * Real.cos θ₁) ^ 2 + (r₁ * Real.sin θ₁) ^ 2 := by
              have : (r₁ * Real.cos θ₁) ^ 2 + (r₁ * Real.sin θ₁) ^ 2 =
                r₁ ^ 2 * (Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) := by ring
              rw [this, hs1, mul_one]
          _ = (r₂ * Real.cos θ₂) ^ 2 + (r₂ * Real.sin θ₂) ^ 2 := by rw [h0, h1]
          _ = r₂ ^ 2 := by
              have : (r₂ * Real.cos θ₂) ^ 2 + (r₂ * Real.sin θ₂) ^ 2 =
                r₂ ^ 2 * (Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2) := by ring
              rw [this, hs2, mul_one]
      nlinarith
    subst hr_eq
    have hu_eq : unitDir θ₁ = unitDir θ₂ := by
      ext m; have := congrFun hdiff m
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ hr₁p.ne' this
    have hcos1 : Real.cos (θ₂ - θ₁) = 1 := by
      rw [← dot2_unitDir_unitDir, ← hu_eq]
      simp only [dot2, unitDir_zero, unitDir_one]
      have := Real.sin_sq_add_cos_sq θ₁; nlinarith
    have hlo_all₁ : β 0 ≤ θ₁ := by
      have : β 0 ≤ ang6 β i := by fin_cases i <;> simp only [ang6] <;> linarith
      linarith
    have hhi_all₁ : θ₁ ≤ β 0 + 2 * Real.pi := by
      have : ang6End β i ≤ β 0 + 2 * Real.pi := by fin_cases i <;> simp only [ang6End] <;> linarith
      linarith
    have hlo_all₂ : β 0 ≤ θ₂ := by
      have : β 0 ≤ ang6 β j := by fin_cases j <;> simp only [ang6] <;> linarith
      linarith
    have hhi_all₂ : θ₂ ≤ β 0 + 2 * Real.pi := by
      have : ang6End β j ≤ β 0 + 2 * Real.pi := by fin_cases j <;> simp only [ang6End] <;> linarith
      linarith
    have hcross_eq : ∀ ψ, θ₁ = ψ →
        cross2 (unitDir ψ) (x - p) = 0 := fun ψ hψ => by
      rw [hx₁, add_sub_cancel_left, cross2_smul_right, hψ, cross2_self, mul_zero]
    have hcross_pi : ∀ ψ, θ₁ = ψ + Real.pi →
        cross2 (unitDir ψ) (x - p) = 0 := fun ψ hψ => by
      rw [hx₁, add_sub_cancel_left, cross2_smul_right, hψ, unitDir_add_pi,
        cross2_neg_right, cross2_self, neg_zero, mul_zero]
    have hcross_2pi : ∀ ψ, θ₁ = ψ + 2 * Real.pi →
        cross2 (unitDir ψ) (x - p) = 0 := fun ψ hψ => by
      have h2 : ψ + 2 * Real.pi = (ψ + Real.pi) + Real.pi := by ring
      rw [hx₁, add_sub_cancel_left, cross2_smul_right, hψ, h2, unitDir_add_pi,
        unitDir_add_pi, neg_neg, cross2_self, mul_zero]
    have hsin_half : Real.sin ((θ₂ - θ₁) / 2) = 0 := by
      have h2 : θ₂ - θ₁ = 2 * ((θ₂ - θ₁) / 2) := by ring
      rw [h2, Real.cos_two_mul] at hcos1
      have hsc := Real.sin_sq_add_cos_sq ((θ₂ - θ₁) / 2)
      nlinarith
    have hdiff_cases : θ₁ = θ₂ ∨ θ₂ - θ₁ = 2 * Real.pi ∨ θ₂ - θ₁ = -(2 * Real.pi) := by
      let u := (θ₂ - θ₁) / 2
      have hu_lo : -Real.pi ≤ u := by dsimp only [u]; linarith
      have hu_hi : u ≤ Real.pi := by dsimp only [u]; linarith
      rcases eq_or_lt_of_le hu_lo with hneg | hgt
      · right; right; dsimp only [u] at hneg; linarith
      rcases eq_or_lt_of_le hu_hi with hpos | hlt
      · right; left; dsimp only [u] at hpos; linarith
      left
      by_contra hne
      rcases lt_or_gt_of_ne (show u ≠ 0 by intro hz; apply hne; dsimp only [u] at hz; linarith) with hlt0 | hgt0
      · have hsp := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -u) (by linarith : -u < Real.pi)
        rw [Real.sin_neg] at hsp; linarith
      · have hsp := Real.sin_pos_of_pos_of_lt_pi hgt0 hlt
        linarith
    rcases hdiff_cases with rfl | h2pi | hm2pi
    · let pt7 : ℕ → ℝ := fun n =>
        match n with
        | 0 => β 0
        | 1 => β 1
        | 2 => β 2
        | 3 => β 0 + Real.pi
        | 4 => β 1 + Real.pi
        | 5 => β 2 + Real.pi
        | _ => β 0 + 2 * Real.pi
      have hpt7_step : ∀ n < 6, pt7 n ≤ pt7 (n + 1) := by
        intro n hn; interval_cases n <;> simp only [pt7] <;> linarith
      have hpt7_mono : ∀ a b, a ≤ b → b ≤ 6 → pt7 a ≤ pt7 b := by
        intro a b hab hb
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          rw [ha0]
        | succ m ih =>
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_refl _
          · exact le_trans (ih (by omega) (by omega)) (hpt7_step m (by omega))
      have hang_eq : ∀ k : Fin 6, ang6 β k = pt7 k.1 ∧ ang6End β k = pt7 (k.1 + 1) := by
        intro k; rcases k with ⟨k, hk⟩; interval_cases k <;> exact ⟨rfl, rfl⟩
      have hend_in_L : ∀ k : Fin 6, θ₁ = ang6End β k → x ∈ L := by
        intro k hk
        rcases k with ⟨k, hklt⟩
        interval_cases k
        · exact Or.inr (Or.inl (hcross_eq (β 1) hk))
        · exact Or.inr (Or.inr (hcross_eq (β 2) hk))
        · exact Or.inl (hcross_pi (β 0) hk)
        · exact Or.inr (Or.inl (hcross_pi (β 1) hk))
        · exact Or.inr (Or.inr (hcross_pi (β 2) hk))
        · exact Or.inl (hcross_2pi (β 0) hk)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hle : ang6End β i ≤ ang6 β j := by
          rw [(hang_eq i).2, (hang_eq j).1]
          exact hpt7_mono (i.1 + 1) j.1 (by omega) (by omega)
        exact hend_in_L i (le_antisymm hhi₁ (le_trans hle hlo₂))
      · have hle : ang6End β j ≤ ang6 β i := by
          rw [(hang_eq j).2, (hang_eq i).1]
          exact hpt7_mono (j.1 + 1) i.1 (by omega) (by omega)
        exact hend_in_L j (le_antisymm hhi₂ (le_trans hle hlo₁))
    · left; exact hcross_eq (β 0) (by linarith)
    · left; exact hcross_2pi (β 0) (by linarith)
  have hmeas_sum : ∀ J : Finset (Fin 6),
      μ (⋃ i ∈ J, sectorCone6 p β i) = ∑ i ∈ J, μ (sectorCone6 p β i) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has]
      have hmeas_s : MeasurableSet (⋃ i ∈ s, sectorCone6 p β i) :=
        MeasurableSet.biUnion s.countable_toSet fun i _ => hmeas_i i
      have h1 := measure_union_add_inter (μ := μ) (sectorCone6 p β a) hmeas_s
      have hinter0 : μ (sectorCone6 p β a ∩ ⋃ i ∈ s, sectorCone6 p β i) = 0 := by
        refine measure_mono_null ?_ hL0
        intro x ⟨hxa, hxs⟩
        simp only [Set.mem_iUnion] at hxs
        rcases hxs with ⟨b, hbs, hxb⟩
        exact hinter_sub a b (fun hab => has (hab ▸ hbs)) ⟨hxa, hxb⟩
      rw [hinter0, add_zero] at h1
      rw [h1, ih]
  rw [hmeas_sum I, ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)]
  simp only [heq, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Core Boros-Füredi bound for point sets of size `6 * m` (`m ≥ 1`). -/
lemma boros_furedi_div6 {P : Finset (Fin 2 → ℝ)} {m : ℕ} (hm : 1 ≤ m) (hcard : P.card = 6 * m) :
    ∃ p : Fin 2 → ℝ,
      8 * m ^ 3 ≤ (((P.powersetCard 3).filter
        (fun T : Finset (Fin 2 → ℝ) => p ∈ convexHull ℝ (T : Set (Fin 2 → ℝ)))).card) := by
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
  -- Step 1: Apply continuous_ceder to pertMeas P K for every K
  have hceder : ∀ K : ℕ, ∃ (p : Fin 2 → ℝ) (β : Fin 3 → ℝ),
      0 ≤ β 0 ∧ β 0 < β 1 ∧ β 1 < β 2 ∧ β 2 < β 0 + Real.pi ∧ β 0 ≤ Real.pi ∧
      ∀ i : Fin 6, (pertMeas P K (sectorCone6 p β i)).toReal = 1 / 6 := fun K =>
    @continuous_ceder (pertMeas P K) (pertMeas_isProbabilityMeasure hP_ne K)
      (pertMeas_hyperplaneNull2 P K) (pertMeas_open_pos P K)
  choose pK βK hβ0_nn hβ01 hβ12 hβ20 hβ0_pi hμK_eq using hceder
  -- Step 2: Uniform radius bound on pK for large K
  obtain ⟨R, hR_pos, hR_bound⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ a ∈ P, a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 := by
    let M : ℝ := 1 + ∑ a ∈ P, (a 0 ^ 2 + a 1 ^ 2)
    refine ⟨M, ?_, fun a ha => ?_⟩
    · have hsum_nn : 0 ≤ ∑ a ∈ P, (a 0 ^ 2 + a 1 ^ 2) :=
        Finset.sum_nonneg fun x _ => by positivity
      linarith
    · have hle : a 0 ^ 2 + a 1 ^ 2 ≤ ∑ b ∈ P, (b 0 ^ 2 + b 1 ^ 2) :=
        Finset.single_le_sum (f := fun b : Fin 2 → ℝ => b 0 ^ 2 + b 1 ^ 2)
          (fun x _ => by positivity) ha
      have hM1 : 1 ≤ M := by
        have hsum_nn : 0 ≤ ∑ b ∈ P, (b 0 ^ 2 + b 1 ^ 2) :=
          Finset.sum_nonneg fun x _ => by positivity
        linarith
      nlinarith
  have htail1 := tendsto_gauss2_tail (δ := (1 : ℝ)) zero_lt_one
  have hK_bound_ev : ∀ᶠ K : ℕ in Filter.atTop,
      1 / ((K + 2 : ℕ) : ℝ) + (gauss2 {x : Fin 2 → ℝ | 1 * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖}).toReal < 1 / 6 := by
    have hw_tend : Filter.Tendsto (fun K : ℕ => (1 : ℝ) / ((K + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun K : ℕ => ((K + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)
      exact tendsto_const_nhds.div_atTop h1
    have hsum := hw_tend.add htail1
    rw [add_zero] at hsum
    exact hsum.eventually (isOpen_Iio (a := (1 / 6 : ℝ)).mem_nhds (by norm_num))
  rcases Filter.eventually_atTop.mp hK_bound_ev with ⟨K₀, hK₀⟩
  have hpK_bound : ∀ K ≥ K₀, pK K ∈ Metric.closedBall (0 : Fin 2 → ℝ) (R + 2) := by
    intro K hK
    have hsq_le : pK K 0 ^ 2 + pK K 1 ^ 2 ≤ (R + 2) ^ 2 := by
      by_contra hgt; push Not at hgt
      obtain ⟨i, hi_sub⟩ := exists_sectorCone6_subset_halfplane (pK K) (pK K)
        (hβ01 K) (hβ12 K) (hβ20 K)
      have hdisj_ball : ∀ a ∈ P, sectorCone6 (pK K) (βK K) i ⊆ (Metric.ball a 1)ᶜ := by
        intro a ha x hx hxball
        have hdot : 0 ≤ dot2 (pK K) (x - pK K) := hi_sub hx
        have hdist : ‖x - a‖ < 1 := by rwa [← dist_eq_norm]
        have hx0 : |x 0 - a 0| ≤ 1 := (norm_le_pi_norm (x - a) 0).trans hdist.le
        have hx1 : |x 1 - a 1| ≤ 1 := (norm_le_pi_norm (x - a) 1).trans hdist.le
        have hsqa : a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 := hR_bound a ha
        have hsqx : x 0 ^ 2 + x 1 ^ 2 ≤ (R + 2) ^ 2 := by
          have ha0 : a 0 ^ 2 ≤ R ^ 2 := by nlinarith
          have ha1 : a 1 ^ 2 ≤ R ^ 2 := by nlinarith
          have hba0 : |a 0| ≤ R := abs_le.mpr (abs_le_of_sq_le_sq' ha0 (by linarith))
          have hba1 : |a 1| ≤ R := abs_le.mpr (abs_le_of_sq_le_sq' ha1 (by linarith))
          have hcs : a 0 * (x 0 - a 0) + a 1 * (x 1 - a 1) ≤ 2 * R := by
            have h1 : a 0 * (x 0 - a 0) ≤ |a 0| * |x 0 - a 0| := by
              rw [← abs_mul]; exact le_abs_self _
            have h2 : a 1 * (x 1 - a 1) ≤ |a 1| * |x 1 - a 1| := by
              rw [← abs_mul]; exact le_abs_self _
            nlinarith [abs_nonneg (a 0), abs_nonneg (a 1)]
          have hd0 : (x 0 - a 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx0]
          have hd1 : (x 1 - a 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx1]
          have hexp : x 0 ^ 2 + x 1 ^ 2 =
              (a 0 ^ 2 + a 1 ^ 2) + 2 * (a 0 * (x 0 - a 0) + a 1 * (x 1 - a 1)) +
              ((x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2) := by ring
          nlinarith
        have hcs2 : (dot2 (pK K) x) ^ 2 ≤ (pK K 0 ^ 2 + pK K 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
          simp only [dot2]
          nlinarith [sq_nonneg (pK K 0 * x 1 - pK K 1 * x 0)]
        have hdot_expand : dot2 (pK K) (x - pK K) = dot2 (pK K) x - (pK K 0 ^ 2 + pK K 1 ^ 2) := by
          simp only [dot2, Pi.sub_apply]; ring
        have hpos_p : 0 < pK K 0 ^ 2 + pK K 1 ^ 2 := by nlinarith
        nlinarith
      have hK2 : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
      have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP_ne.card_pos
      have hw0_le : 1 / ((K + 2 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hK2]; push_cast; linarith
      have hw1_nn : 0 ≤ (1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ) :=
        div_nonneg (sub_nonneg.mpr hw0_le) hPpos.le
      have hle_m : (pertMeas P K (sectorCone6 (pK K) (βK K) i)).toReal ≤
          1 / ((K + 2 : ℕ) : ℝ) + (gauss2 {x : Fin 2 → ℝ | 1 * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖}).toReal := by
        have h1 : pertMeas P K (sectorCone6 (pK K) (βK K) i) ≤
            ENNReal.ofReal (1 / ((K + 2 : ℕ) : ℝ)) * 1 +
            ENNReal.ofReal ((1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ)) *
              ((P.card : ℝ≥0∞) * gauss2 {x : Fin 2 → ℝ | 1 * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖}) := by
          rw [pertMeas_apply]
          refine add_le_add ?_ ?_
          · exact mul_le_mul (le_refl _) ((measure_mono (Set.subset_univ _)).trans_eq gauss2_univ)
              zero_le zero_le
          · refine mul_le_mul (le_refl _) ?_ zero_le zero_le
            calc ∑ a ∈ P, scaledGauss a K (sectorCone6 (pK K) (βK K) i)
                ≤ ∑ a ∈ P, scaledGauss a K (Metric.ball a 1)ᶜ :=
                  Finset.sum_le_sum fun a ha => measure_mono (hdisj_ball a ha)
              _ = ∑ _a ∈ P, gauss2 {x : Fin 2 → ℝ | 1 * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖} := by
                  refine Finset.sum_congr rfl fun a _ => scaledGauss_compl_ball_eq a K zero_lt_one
              _ = (P.card : ℝ≥0∞) * gauss2 {x : Fin 2 → ℝ | 1 * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖} := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        have hne_top1 : ENNReal.ofReal (1 / ((K + 2 : ℕ) : ℝ)) * 1 ≠ ⊤ := by simp
        have hne_top2 : ENNReal.ofReal ((1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ)) *
            ((P.card : ℝ≥0∞) * gauss2 {x : Fin 2 → ℝ | 1 * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖}) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top gauss2 _))
        have htoR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne_top1, hne_top2⟩) h1
        rw [ENNReal.toReal_add hne_top1 hne_top2, mul_one, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw1_nn,
          ENNReal.toReal_natCast] at htoR
        have hfac : (1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ) * (P.card : ℝ) ≤ 1 := by
          rw [div_mul_cancel₀ _ hPpos.ne']; linarith [show (0 : ℝ) ≤ 1 / ((K + 2 : ℕ) : ℝ) by positivity]
        have hnn_g := ENNReal.toReal_nonneg (a := gauss2 {x : Fin 2 → ℝ | 1 * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖})
        nlinarith
      linarith [hμK_eq K i, hK₀ K hK]
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
    intro j
    rw [Real.norm_eq_abs, abs_le]
    by_cases hj : j = 0
    · subst hj; exact abs_le_of_sq_le_sq' (by nlinarith) (by linarith)
    · have h1 : j = 1 := by omega
      subst h1; exact abs_le_of_sq_le_sq' (by nlinarith) (by linarith)
  -- Step 3: Extract convergent subsequence on compact set
  let CompSet : Set ((Fin 2 → ℝ) × (Fin 3 → ℝ)) :=
    Metric.closedBall (0 : Fin 2 → ℝ) (R + 2) ×ˢ Set.univ.pi (fun _ : Fin 3 => Set.Icc 0 (2 * Real.pi))
  have hComp : IsCompact CompSet :=
    (isCompact_closedBall (0 : Fin 2 → ℝ) (R + 2)).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hmem_comp : ∀ n : ℕ, (pK (n + K₀), βK (n + K₀)) ∈ CompSet := by
    intro n
    refine ⟨hpK_bound (n + K₀) (Nat.le_add_left K₀ n), fun j _ => ?_⟩
    by_cases h0 : j = 0
    · subst h0; exact ⟨hβ0_nn _, by linarith [hβ0_pi (n + K₀), Real.pi_pos]⟩
    · by_cases h1 : j = 1
      · subst h1
        exact ⟨by linarith [hβ0_nn (n + K₀), hβ01 (n + K₀)],
               by linarith [hβ12 (n + K₀), hβ20 (n + K₀), hβ0_pi (n + K₀)]⟩
      · have h2 : j = 2 := by omega
        subst h2
        exact ⟨by linarith [hβ0_nn (n + K₀), hβ01 (n + K₀), hβ12 (n + K₀)],
               by linarith [hβ20 (n + K₀), hβ0_pi (n + K₀)]⟩
  obtain ⟨⟨p, β⟩, _, φ, hφ_mono, hlim⟩ := hComp.tendsto_subseq hmem_comp
  let ψ : ℕ → ℕ := fun k => φ k + K₀
  have hψ_top : Filter.Tendsto ψ Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => Nat.le_add_right (φ k) K₀) hφ_mono.tendsto_atTop
  have hp_tend : Filter.Tendsto (fun k => pK (ψ k)) Filter.atTop (nhds p) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hβ_tend : ∀ j : Fin 3, Filter.Tendsto (fun k => βK (ψ k) j) Filter.atTop (nhds (β j)) :=
    fun j => ((continuous_apply j).comp continuous_snd).continuousAt.tendsto.comp hlim
  have hβ_01 : β 0 ≤ β 1 := le_of_tendsto_of_tendsto (hβ_tend 0) (hβ_tend 1)
    (Filter.Eventually.of_forall fun k => (hβ01 (ψ k)).le)
  have hβ_12 : β 1 ≤ β 2 := le_of_tendsto_of_tendsto (hβ_tend 1) (hβ_tend 2)
    (Filter.Eventually.of_forall fun k => (hβ12 (ψ k)).le)
  have hβ_20 : β 2 ≤ β 0 + Real.pi := le_of_tendsto_of_tendsto (hβ_tend 2)
    ((hβ_tend 0).add tendsto_const_nhds)
    (Filter.Eventually.of_forall fun k => (hβ20 (ψ k)).le)
  -- Step 4: Verify Hall's condition for every subset I ⊆ Fin 6
  have hhall_I : ∀ I : Finset (Fin 6),
      I.card * m ≤ (P.filter (fun a => ∃ i ∈ I, a ∈ sectorCone6 p β i)).card := by
    intro I
    let Good := P.filter (fun a => ∃ i ∈ I, a ∈ sectorCone6 p β i)
    let Bad := P \ Good
    have hang_tend : ∀ i : Fin 6,
        Filter.Tendsto (fun k => ang6 (βK (ψ k)) i) Filter.atTop (nhds (ang6 β i)) ∧
        Filter.Tendsto (fun k => ang6End (βK (ψ k)) i) Filter.atTop (nhds (ang6End β i)) := by
      intro i
      fin_cases i
      · exact ⟨hβ_tend 0, hβ_tend 1⟩
      · exact ⟨hβ_tend 1, hβ_tend 2⟩
      · exact ⟨hβ_tend 2, (hβ_tend 0).add tendsto_const_nhds⟩
      · exact ⟨(hβ_tend 0).add tendsto_const_nhds, (hβ_tend 1).add tendsto_const_nhds⟩
      · exact ⟨(hβ_tend 1).add tendsto_const_nhds, (hβ_tend 2).add tendsto_const_nhds⟩
      · exact ⟨(hβ_tend 2).add tendsto_const_nhds, (hβ_tend 0).add tendsto_const_nhds⟩
    have hbad_disj : ∀ a ∈ Bad, ∀ i ∈ I,
        ∃ δ > 0, ∀ᶠ k in Filter.atTop,
          Disjoint (Metric.ball a δ) (sectorCone6 (pK (ψ k)) (βK (ψ k)) i) := by
      intro a ha i hi
      have hnot : a ∉ sectorCone6 p β i := by
        intro hmem
        have haP : a ∈ P := (Finset.mem_sdiff.mp ha).1
        have haG : a ∈ Good := Finset.mem_filter.mpr ⟨haP, i, hi, hmem⟩
        exact (Finset.mem_sdiff.mp ha).2 haG
      exact closedCone_eventually_disjoint_ball hp_tend (hang_tend i).1 (hang_tend i).2 hnot
    -- Find a single δ > 0 and single k₀ working for all (a, i) ∈ Bad ×ˢ I
    let Pairs := Bad ×ˢ I
    have hpair_ex : ∀ q : (Fin 2 → ℝ) × Fin 6,
        ∃ δ > 0, ∀ᶠ k in Filter.atTop,
          q ∈ Pairs → Disjoint (Metric.ball q.1 δ) (sectorCone6 (pK (ψ k)) (βK (ψ k)) q.2) := by
      intro q
      by_cases hq : q ∈ Pairs
      · rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        obtain ⟨δ, hδ, hev⟩ := hbad_disj q.1 hq1 q.2 hq2
        exact ⟨δ, hδ, hev.mono fun k hk _ => hk⟩
      · exact ⟨1, zero_lt_one, Filter.Eventually.of_forall fun _ h => absurd h hq⟩
    choose δq hδq_pos hδq_ev using hpair_ex
    let δ : ℝ := if hne : Pairs.Nonempty then Pairs.inf' hne δq else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun q _ => hδq_pos q
      · exact zero_lt_one
    have hδ_le : ∀ q ∈ Pairs, δ ≤ δq q := by
      intro q hq
      have hne : Pairs.Nonempty := ⟨q, hq⟩
      dsimp only [δ]; rw [dite_eq_left hne]
      exact Finset.inf'_le δq hq
    have hev_all : ∀ᶠ k in Filter.atTop,
        ∀ a ∈ Bad, ∀ i ∈ I, Disjoint (Metric.ball a δ) (sectorCone6 (pK (ψ k)) (βK (ψ k)) i) := by
      have hfin : ∀ᶠ k in Filter.atTop, ∀ q ∈ Pairs,
          Disjoint (Metric.ball q.1 (δq q)) (sectorCone6 (pK (ψ k)) (βK (ψ k)) q.2) := by
        rw [Filter.eventually_all_finset]
        intro q hq
        exact (hδq_ev q).mono fun k hk => hk hq
      filter_upwards [hfin] with k hk a ha i hi
      exact (hk (a, i) (Finset.mem_product.mpr ⟨ha, hi⟩)).mono_left
        (Metric.ball_subset_ball (hδ_le (a, i) (Finset.mem_product.mpr ⟨ha, hi⟩)))
    have htail_tend : Filter.Tendsto
        (fun k => 1 / ((ψ k + 2 : ℕ) : ℝ) +
          (gauss2 {x : Fin 2 → ℝ | δ * ((ψ k + 1 : ℕ) : ℝ) ≤ ‖x‖}).toReal)
        Filter.atTop (nhds 0) := by
      have hw : Filter.Tendsto (fun k => (1 : ℝ) / ((ψ k + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun k => ((ψ k + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.comp ((Filter.tendsto_add_atTop_nat 2).comp hψ_top)
        exact tendsto_const_nhds.div_atTop h1
      have ht := (tendsto_gauss2_tail hδ_pos).comp hψ_top
      simpa using hw.add ht
    have hsmall : ∀ᶠ k in Filter.atTop,
        1 / ((ψ k + 2 : ℕ) : ℝ) +
          (gauss2 {x : Fin 2 → ℝ | δ * ((ψ k + 1 : ℕ) : ℝ) ≤ ‖x‖}).toReal < 1 / (6 * (m : ℝ)) :=
      htail_tend.eventually (isOpen_Iio (a := (1 / (6 * (m : ℝ)))).mem_nhds
        (by change (0 : ℝ) < 1 / (6 * (m : ℝ)); positivity))
    obtain ⟨k, hdisj_k, hsmall_k⟩ := (hev_all.and hsmall).exists
    let K := ψ k
    let U_k : Set (Fin 2 → ℝ) := ⋃ i ∈ I, sectorCone6 (pK K) (βK K) i
    have hI_meas : (pertMeas P K U_k).toReal = (I.card : ℝ) / 6 :=
      @measure_biUnion_sectorCone6_eq (pertMeas P K) (pertMeas_isProbabilityMeasure hP_ne K)
        (pertMeas_hyperplaneNull2 P K) (pK K) (βK K) (hβ01 K) (hβ12 K) (hβ20 K) (hμK_eq K) I
    have hK2 : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
    have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP_ne.card_pos
    have hw0_le : 1 / ((K + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hK2]; push_cast; linarith
    have hw1_nn : 0 ≤ (1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ) :=
      div_nonneg (sub_nonneg.mpr hw0_le) hPpos.le
    have hP_split : ∑ a ∈ P, scaledGauss a K U_k =
        (∑ a ∈ Good, scaledGauss a K U_k) + (∑ a ∈ Bad, scaledGauss a K U_k) := by
      have hsubG : Good ⊆ P := Finset.filter_subset _ P
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsubG]
    have hgood_le : ∑ a ∈ Good, scaledGauss a K U_k ≤ (Good.card : ℝ≥0∞) := by
      calc ∑ a ∈ Good, scaledGauss a K U_k
          ≤ ∑ _a ∈ Good, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun a _ => (measure_mono (Set.subset_univ _)).trans_eq (scaledGauss_univ a K)
        _ = (Good.card : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hbad_le : ∑ a ∈ Bad, scaledGauss a K U_k ≤
        (P.card : ℝ≥0∞) * gauss2 {x : Fin 2 → ℝ | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖} := by
      calc ∑ a ∈ Bad, scaledGauss a K U_k
          ≤ ∑ a ∈ Bad, scaledGauss a K (Metric.ball a δ)ᶜ := by
            refine Finset.sum_le_sum fun a ha => measure_mono ?_
            intro x hx hxball
            simp only [U_k, Set.mem_iUnion] at hx
            rcases hx with ⟨i, hi, hxi⟩
            exact Set.disjoint_left.mp (hdisj_k a ha i hi) hxball hxi
        _ = ∑ _a ∈ Bad, gauss2 {x : Fin 2 → ℝ | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖} :=
            Finset.sum_congr rfl fun a _ => scaledGauss_compl_ball_eq a K hδ_pos
        _ = (Bad.card : ℝ≥0∞) * gauss2 {x : Fin 2 → ℝ | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖} := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P.card : ℝ≥0∞) * gauss2 {x : Fin 2 → ℝ | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖} :=
            mul_le_mul (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) (le_refl _)
              zero_le zero_le
    have hbound_E : pertMeas P K U_k ≤
        ENNReal.ofReal (1 / ((K + 2 : ℕ) : ℝ)) * 1 +
        ENNReal.ofReal ((1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ)) *
          ((Good.card : ℝ≥0∞) +
            (P.card : ℝ≥0∞) * gauss2 {x : Fin 2 → ℝ | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖}) := by
      rw [pertMeas_apply]
      refine add_le_add ?_ ?_
      · exact mul_le_mul (le_refl _) ((measure_mono (Set.subset_univ _)).trans_eq gauss2_univ)
          zero_le zero_le
      · rw [hP_split]
        exact mul_le_mul (le_refl _) (add_le_add hgood_le hbad_le) zero_le zero_le
    have hnt1 : ENNReal.ofReal (1 / ((K + 2 : ℕ) : ℝ)) * 1 ≠ ⊤ := by simp
    have hnt_g : (Good.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hnt_b : (P.card : ℝ≥0∞) * gauss2 {x : Fin 2 → ℝ | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖} ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top gauss2 _)
    have hnt2 : ENNReal.ofReal ((1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ)) *
        ((Good.card : ℝ≥0∞) +
          (P.card : ℝ≥0∞) * gauss2 {x : Fin 2 → ℝ | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖}) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hnt_g, hnt_b⟩)
    have hbound_R := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hnt1, hnt2⟩) hbound_E
    rw [hI_meas, ENNReal.toReal_add hnt1 hnt2, mul_one, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hw1_nn, ENNReal.toReal_add hnt_g hnt_b,
      ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hbound_R
    have hPcard_R : (P.card : ℝ) = 6 * (m : ℝ) := by exact_mod_cast hcard
    have hw1_le : (1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ) ≤ 1 / (6 * (m : ℝ)) := by
      rw [hPcard_R]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith [show (0 : ℝ) ≤ 1 / ((K + 2 : ℕ) : ℝ) by positivity]
    have hfac_le : (1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ) * (P.card : ℝ) ≤ 1 := by
      rw [div_mul_cancel₀ _ hPpos.ne']; linarith [show (0 : ℝ) ≤ 1 / ((K + 2 : ℕ) : ℝ) by positivity]
    have hnn_g := ENNReal.toReal_nonneg (a := gauss2 {x : Fin 2 → ℝ | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖})
    have hgood_nn : (0 : ℝ) ≤ (Good.card : ℝ) := Nat.cast_nonneg _
    have hineq : (I.card : ℝ) / 6 < (Good.card : ℝ) / (6 * (m : ℝ)) + 1 / (6 * (m : ℝ)) := by
      have hterm1 : (1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ) * (Good.card : ℝ) ≤
          (Good.card : ℝ) / (6 * (m : ℝ)) := by
        calc (1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ) * (Good.card : ℝ)
            ≤ (1 / (6 * (m : ℝ))) * (Good.card : ℝ) := mul_le_mul_of_nonneg_right hw1_le hgood_nn
          _ = (Good.card : ℝ) / (6 * (m : ℝ)) := by ring
      have hterm2 : (1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ) *
          ((P.card : ℝ) * (gauss2 {x : Fin 2 → ℝ | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖}).toReal) ≤
          (gauss2 {x : Fin 2 → ℝ | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖}).toReal := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left hnn_g hfac_le
      have hdist : (1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ) *
          ((Good.card : ℝ) +
            (P.card : ℝ) * (gauss2 {x : Fin 2 → ℝ | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖}).toReal) =
          (1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ) * (Good.card : ℝ) +
          (1 - 1 / ((K + 2 : ℕ) : ℝ)) / (P.card : ℝ) *
            ((P.card : ℝ) * (gauss2 {x : Fin 2 → ℝ | δ * ((K + 1 : ℕ) : ℝ) ≤ ‖x‖}).toReal) := by ring
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt_R : (I.card : ℝ) * (m : ℝ) < (Good.card : ℝ) + 1 := by
      have hmul := mul_lt_mul_of_pos_right hineq (show (0 : ℝ) < 6 * (m : ℝ) by positivity)
      have hL : (I.card : ℝ) / 6 * (6 * (m : ℝ)) = (I.card : ℝ) * (m : ℝ) := by ring
      have hR : ((Good.card : ℝ) / (6 * (m : ℝ)) + 1 / (6 * (m : ℝ))) * (6 * (m : ℝ)) =
          (Good.card : ℝ) + 1 := by
        have h6m_ne : 6 * (m : ℝ) ≠ 0 := by positivity
        rw [add_mul, div_mul_cancel₀ _ h6m_ne, div_mul_cancel₀ _ h6m_ne]
      linarith
    have hlt_N : I.card * m < Good.card + 1 := by exact_mod_cast hlt_R
    show I.card * m ≤ Good.card
    omega
  -- Step 5: Hall's Marriage Theorem -> injective g : Fin 6 × Fin m → Fin 2 → ℝ
  let t : Fin 6 × Fin m → Finset (Fin 2 → ℝ) := fun q => P.filter (fun a => a ∈ sectorCone6 p β q.1)
  have hhall : ∀ s : Finset (Fin 6 × Fin m), s.card ≤ (s.biUnion t).card := by
    intro s
    let I : Finset (Fin 6) := s.image Prod.fst
    have hs_sub : s ⊆ I ×ˢ (Finset.univ : Finset (Fin m)) := by
      intro q hq
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hq, Finset.mem_univ _⟩
    have hs_card : s.card ≤ I.card * m := by
      calc s.card ≤ (I ×ˢ (Finset.univ : Finset (Fin m))).card := Finset.card_le_card hs_sub
        _ = I.card * m := by simp [Finset.card_product]
    have hbiUnion_eq : s.biUnion t = P.filter (fun a => ∃ i ∈ I, a ∈ sectorCone6 p β i) := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter, t, I, Finset.mem_image]
      constructor
      · rintro ⟨⟨i, j⟩, hij, haP, hcone⟩
        exact ⟨haP, i, ⟨⟨i, j⟩, hij, rfl⟩, hcone⟩
      · rintro ⟨haP, i, ⟨⟨i', j⟩, hij, rfl⟩, hcone⟩
        exact ⟨⟨i', j⟩, hij, haP, hcone⟩
    rw [hbiUnion_eq]
    exact le_trans hs_card (hhall_I I)
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  -- Step 6: Double counting with Bukh's 8/20 lemma
  refine ⟨p, ?_⟩
  let GoodTri := (P.powersetCard 3).filter
    (fun T : Finset (Fin 2 → ℝ) => p ∈ convexHull ℝ (T : Set (Fin 2 → ℝ)))
  let GoodOf (σ : Fin 6 → Fin m) : Finset (Finset (Fin 2 → ℝ)) :=
    GoodTri.filter (fun T => T ⊆ Finset.univ.image (fun i : Fin 6 => g (i, σ i)))
  have hlo_σ : ∀ σ : Fin 6 → Fin m, 8 ≤ (GoodOf σ).card := by
    intro σ
    let x : Fin 6 → (Fin 2 → ℝ) := fun i => g (i, σ i)
    have hx_inj : Function.Injective x := fun i₁ i₂ h => by
      have := hg_inj h; exact congrArg Prod.fst this
    have hx_cone : ∀ i : Fin 6, x i ∈ sectorCone6 p β i := fun i =>
      (Finset.mem_filter.mp (hg_mem (i, σ i))).2
    have h8 := bukh_eight_of_twenty hβ_01 hβ_12 hβ_20 hx_inj hx_cone
    refine le_trans h8 (Finset.card_le_card ?_)
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rw [Finset.mem_filter]
    refine ⟨?_, hT.1.1⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, hT.1.2⟩, hT.2⟩
    intro y hy
    rcases Finset.mem_image.mp (hT.1.1 hy) with ⟨i, _, rfl⟩
    exact (Finset.mem_filter.mp (hg_mem (i, σ i))).1
  have hhi_T : ∀ T ∈ GoodTri,
      (Finset.univ.filter (fun σ : Fin 6 → Fin m =>
        T ⊆ Finset.univ.image (fun i : Fin 6 => g (i, σ i)))).card ≤ m ^ 3 := by
    intro T hT
    let S_T := Finset.univ.filter (fun σ : Fin 6 → Fin m =>
      T ⊆ Finset.univ.image (fun i : Fin 6 => g (i, σ i)))
    by_cases hne : S_T.Nonempty
    · obtain ⟨σ₀, hσ₀⟩ := hne
      have hσ₀_sub : T ⊆ Finset.univ.image (fun i : Fin 6 => g (i, σ₀ i)) :=
        (Finset.mem_filter.mp hσ₀).2
      let I_T : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => g (i, σ₀ i) ∈ T)
      have hI_card : I_T.card = 3 := by
        have hT_card : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
        have hEq : I_T.image (fun i => g (i, σ₀ i)) = T := by
          ext y; simp only [Finset.mem_image, I_T, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hy
            rcases Finset.mem_image.mp (hσ₀_sub hy) with ⟨i, _, rfl⟩
            exact ⟨i, hy, rfl⟩
        have hinj : Function.Injective (fun i : Fin 6 => g (i, σ₀ i)) := fun i₁ i₂ h =>
          congrArg Prod.fst (hg_inj h)
        rw [← hT_card, ← hEq, Finset.card_image_of_injective _ hinj]
      have hcompl_card : I_Tᶜ.card = 3 := by
        rw [Finset.card_compl, Fintype.card_fin, hI_card]
      let restrict : (Fin 6 → Fin m) → ({i : Fin 6 // i ∈ I_Tᶜ} → Fin m) :=
        fun σ j => σ j.1
      have hrestr_inj : Set.InjOn restrict (S_T : Set (Fin 6 → Fin m)) := by
        intro σ₁ hσ₁ σ₂ hσ₂ hEq
        have h1 : T ⊆ Finset.univ.image (fun i : Fin 6 => g (i, σ₁ i)) := (Finset.mem_filter.mp hσ₁).2
        have h2 : T ⊆ Finset.univ.image (fun i : Fin 6 => g (i, σ₂ i)) := (Finset.mem_filter.mp hσ₂).2
        ext i
        by_cases hi : i ∈ I_T
        · have hmemT : g (i, σ₀ i) ∈ T := (Finset.mem_filter.mp hi).2
          rcases Finset.mem_image.mp (h1 hmemT) with ⟨i₁, _, hi₁⟩
          rcases Finset.mem_image.mp (h2 hmemT) with ⟨i₂, _, hi₂⟩
          have hp₁ := hg_inj hi₁
          have hp₂ := hg_inj hi₂
          have hi₁_eq : i₁ = i := congrArg Prod.fst hp₁
          have hi₂_eq : i₂ = i := congrArg Prod.fst hp₂
          have hj₁ : σ₁ i₁ = σ₀ i := congrArg Prod.snd hp₁
          have hj₂ : σ₂ i₂ = σ₀ i := congrArg Prod.snd hp₂
          rw [hi₁_eq] at hj₁; rw [hi₂_eq] at hj₂
          exact congrArg Fin.val (hj₁.trans hj₂.symm)
        · have hic : i ∈ I_Tᶜ := Finset.mem_compl.mpr hi
          exact congrArg Fin.val (congrFun hEq ⟨i, hic⟩)
      calc S_T.card
          = (S_T.image restrict).card := (Finset.card_image_of_injOn hrestr_inj).symm
        _ ≤ Fintype.card ({i : Fin 6 // i ∈ I_Tᶜ} → Fin m) := Finset.card_le_univ _
        _ = m ^ 3 := by
            rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hcompl_card]
    · change S_T.card ≤ m ^ 3
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hsum_eq : ∑ σ : Fin 6 → Fin m, (GoodOf σ).card =
      ∑ T ∈ GoodTri, (Finset.univ.filter (fun σ : Fin 6 → Fin m =>
        T ⊆ Finset.univ.image (fun i : Fin 6 => g (i, σ i)))).card := by
    simp only [GoodOf, Finset.card_filter]
    rw [Finset.sum_comm]
  have hlo_tot : 8 * m ^ 6 ≤ ∑ σ : Fin 6 → Fin m, (GoodOf σ).card := by
    calc 8 * m ^ 6
        = ∑ _σ : Fin 6 → Fin m, 8 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ σ : Fin 6 → Fin m, (GoodOf σ).card := Finset.sum_le_sum fun σ _ => hlo_σ σ
  have hhi_tot : ∑ T ∈ GoodTri, (Finset.univ.filter (fun σ : Fin 6 → Fin m =>
      T ⊆ Finset.univ.image (fun i : Fin 6 => g (i, σ i)))).card ≤ GoodTri.card * m ^ 3 := by
    calc ∑ T ∈ GoodTri, _
        ≤ ∑ _T ∈ GoodTri, m ^ 3 := Finset.sum_le_sum fun T hT => hhi_T T hT
      _ = GoodTri.card * m ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
  have hcomb : 8 * m ^ 3 * m ^ 3 ≤ GoodTri.card * m ^ 3 := by
    have : 8 * m ^ 3 * m ^ 3 = 8 * m ^ 6 := by ring
    omega
  exact Nat.le_of_mul_le_mul_right hcomb (by positivity)

/-- Theorem 1.1 (Boros-Füredi): every set P of n points in the plane has a point in at least
    (2/9 - o(1)) * C(n, 3) closed triangles induced by P. -/
def claim_3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (P : Finset (Fin 2 → ℝ)), N ≤ P.card →
    ∃ q : Fin 2 → ℝ,
      (((P.powersetCard 3).filter
        (fun T : Finset (Fin 2 → ℝ) => q ∈ convexHull ℝ (T : Set (Fin 2 → ℝ)))).card : ℝ) ≥
        (2 / 9 - ε) * (P.card.choose 3 : ℝ)

theorem prove_claim_3 : claim_3 := by
  intro ε hε
  refine ⟨max 12 (Nat.ceil (100 / ε)), fun P hP => ?_⟩
  let n := P.card
  let m := n / 6
  have hn12 : 12 ≤ n := le_trans (le_max_left _ _) hP
  have hn_eps : 100 / ε ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hP))
  have hm1 : 1 ≤ m := by omega
  have h6m_le : 6 * m ≤ n := Nat.mul_div_le n 6
  have h6m_ge : n - 5 ≤ 6 * m := by omega
  obtain ⟨P', hP'_sub, hP'_card⟩ := Finset.exists_subset_card_eq h6m_le
  obtain ⟨q, hq⟩ := boros_furedi_div6 hm1 hP'_card
  refine ⟨q, ?_⟩
  have hmono : (((P'.powersetCard 3).filter
      (fun T : Finset (Fin 2 → ℝ) => q ∈ convexHull ℝ (T : Set (Fin 2 → ℝ)))).card) ≤
      (((P.powersetCard 3).filter
        (fun T : Finset (Fin 2 → ℝ) => q ∈ convexHull ℝ (T : Set (Fin 2 → ℝ)))).card) :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.powersetCard_mono hP'_sub))
  have h8m : (8 * m ^ 3 : ℝ) ≤
      (((P.powersetCard 3).filter
        (fun T : Finset (Fin 2 → ℝ) => q ∈ convexHull ℝ (T : Set (Fin 2 → ℝ)))).card : ℝ) := by
    exact_mod_cast le_trans hq hmono
  by_cases hneg : 2 / 9 - ε ≤ 0
  · have hchoose_nn : (0 : ℝ) ≤ (n.choose 3 : ℝ) := Nat.cast_nonneg _
    have hrhs : (2 / 9 - ε) * (n.choose 3 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hchoose_nn
    linarith [show (0 : ℝ) ≤ (8 * m ^ 3 : ℝ) by positivity]
  · push Not at hneg
    have hchoose_le : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 3
      have hdesc_le : n.descFactorial 3 ≤ n ^ 3 := by
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one]
        have h1 : n - 1 ≤ n := Nat.sub_le n 1
        have h2 : n - 2 ≤ n := Nat.sub_le n 2
        calc (n - 2) * ((n - 1) * n) ≤ n * (n * n) :=
              Nat.mul_le_mul h2 (Nat.mul_le_mul h1 le_rfl)
          _ = n ^ 3 := by ring
      have h6 : 6 * n.choose 3 ≤ n ^ 3 := by
        have hfac : Nat.factorial 3 = 6 := by decide
        rw [hfac] at hdesc
        omega
      have h6R : (6 : ℝ) * (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast h6
      linarith
    have hrhs_le : (2 / 9 - ε) * (n.choose 3 : ℝ) ≤ (2 / 9 - ε) * ((n : ℝ) ^ 3 / 6) :=
      mul_le_mul_of_nonneg_left hchoose_le hneg.le
    have hnR : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
    have h6mR : (n : ℝ) - 5 ≤ 6 * (m : ℝ) := by
      have h1 : n ≤ 6 * m + 5 := by omega
      have h2 : (n : ℝ) ≤ 6 * (m : ℝ) + 5 := by exact_mod_cast h1
      linarith
    have hcube : ((n : ℝ) - 5) ^ 3 ≤ (6 * (m : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) h6mR 3
    have h8m_ge : ((n : ℝ) - 5) ^ 3 / 27 ≤ 8 * (m : ℝ) ^ 3 := by linarith
    have heps_n : 100 ≤ ε * (n : ℝ) := by rwa [div_le_iff₀' hε] at hn_eps
    have hgap : (2 / 9 - ε) * ((n : ℝ) ^ 3 / 6) ≤ ((n : ℝ) - 5) ^ 3 / 27 := by
      have h1 : 15 * (n : ℝ) ^ 2 ≤ ε * (n : ℝ) ^ 3 := by nlinarith
      have h2 : 0 ≤ 75 * (n : ℝ) - 125 := by linarith
      nlinarith
    linarith

end Audit.A3555
