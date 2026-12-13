import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A3253

open scoped Classical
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

/-- General position in R^d: every subset of size at most d + 1 is affinely independent. -/
def InGeneralPosition {d : ℕ} (P : Finset (Fin d → ℝ)) : Prop :=
  ∀ S ⊆ P, S.card ≤ d + 1 → AffineIndependent ℝ (fun p : S => (p : Fin d → ℝ))

/-- Lemma 9.3 (open regions of the hyperplane arrangement spanned by P in general position). -/
def claim_2 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n →
    ∀ (P : Finset (Fin d → ℝ)), P.card = n → InGeneralPosition P →
      ∃ (k : ℕ) (R : Fin k → Set (Fin d → ℝ)),
        k ≤ n ^ (d ^ 2) ∧
        (∀ x : Fin d → ℝ,
          (∀ T ∈ P.powersetCard d, x ∉ affineSpan ℝ (T : Set (Fin d → ℝ))) →
          ∃ i : Fin k, x ∈ R i) ∧
        (∀ (i : Fin k) (x y : Fin d → ℝ), x ∈ R i → y ∈ R i →
          ∀ S ∈ P.powersetCard (d + 1),
            x ∈ convexHull ℝ (S : Set (Fin d → ℝ)) ↔
            y ∈ convexHull ℝ (S : Set (Fin d → ℝ)))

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

/-! Proof of claim_2 (Lemma 9.3) -/

lemma choose_le_pow_nat (m i : ℕ) : m.choose i ≤ m ^ i := by
  have h1 : i.factorial * m.choose i = m.descFactorial i :=
    (Nat.descFactorial_eq_factorial_mul_choose m i).symm
  have h2 : m.descFactorial i ≤ m ^ i := Nat.descFactorial_le_pow m i
  have hpos : 1 ≤ i.factorial := Nat.factorial_pos i
  calc m.choose i = 1 * m.choose i := (one_mul _).symm
    _ ≤ i.factorial * m.choose i := Nat.mul_le_mul_right _ hpos
    _ = m.descFactorial i := h1
    _ ≤ m ^ i := h2

lemma sum_choose_le_add_one_pow (m d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), m.choose i ≤ (m + 1) ^ d := by
  rw [add_pow]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hpos : 1 ≤ d.choose i := Nat.choose_pos (by omega)
  have hpow : m.choose i ≤ m ^ i := choose_le_pow_nat m i
  simp only [one_pow, mul_one]
  calc m.choose i ≤ m ^ i := hpow
    _ = m ^ i * 1 := (mul_one _).symm
    _ ≤ m ^ i * d.choose i := Nat.mul_le_mul_left _ hpos

lemma choose_add_one_le_pow {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    n.choose d + 1 ≤ n ^ d := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hlt : 1 < d := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  · by_cases hm : n.choose d = 0
    · rw [hm]
      have : 1 ≤ n ^ d := Nat.one_le_pow d n (by omega)
      omega
    · have hfac : 2 ≤ d.factorial := by
        calc 2 = Nat.factorial 2 := by norm_num
          _ ≤ d.factorial := Nat.factorial_le hd
      have hdesc : d.factorial * n.choose d ≤ n ^ d := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n d
      have h2m : 2 * n.choose d ≤ n ^ d :=
        le_trans (Nat.mul_le_mul_right _ hfac) hdesc
      omega

lemma sum_choose_powersetCard_le {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (d + 1), (n.choose d).choose i ≤ n ^ (d ^ 2) := by
  calc ∑ i ∈ Finset.range (d + 1), (n.choose d).choose i
      ≤ (n.choose d + 1) ^ d := sum_choose_le_add_one_pow (n.choose d) d
    _ ≤ (n ^ d) ^ d := Nat.pow_le_pow_left (choose_add_one_le_pow hd hn) d
    _ = n ^ (d * d) := (pow_mul n d d).symm
    _ = n ^ (d ^ 2) := by rw [sq]

lemma sum_choose_succ_eq (m d : ℕ) :
    ∑ i ∈ Finset.range (d + 2), (m + 1).choose i =
      (∑ i ∈ Finset.range (d + 2), m.choose i) +
      (∑ i ∈ Finset.range (d + 1), m.choose i) := by
  rw [Finset.sum_range_succ' _ (d + 1)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Nat.succ_eq_add_one]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ i ∈ Finset.range (d + 2), m.choose i =
      (∑ i ∈ Finset.range (d + 1), m.choose (i + 1)) + 1 := by
    rw [Finset.sum_range_succ' _ (d + 1), Nat.choose_zero_right]
  omega

noncomputable def realizedSigns {V : Type} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (f : Fin m → (V →ᵃ[ℝ] ℝ)) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun s : Fin m → Bool =>
    ∃ x : V, ∀ j : Fin m, if s j then 0 < f j x else f j x < 0

lemma card_realizedSigns_le :
    ∀ (m : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (f : Fin m → (V →ᵃ[ℝ] ℝ)),
      (realizedSigns f).card ≤ ∑ i ∈ Finset.range (Module.finrank ℝ V + 1), m.choose i := by
  intro m
  induction m with
  | zero =>
    intro V _ _ _ f
    have hsum : ∑ i ∈ Finset.range (Module.finrank ℝ V + 1), (0 : ℕ).choose i = 1 := by
      rw [Finset.sum_range_succ']
      simp
    rw [hsum]
    calc (realizedSigns f).card ≤ Fintype.card (Fin 0 → Bool) := Finset.card_le_univ _
      _ = 1 := by simp
  | succ m ih =>
    intro V _ _ _ f
    cases hdim : Module.finrank ℝ V with
    | zero =>
      haveI : Subsingleton V := Module.finrank_zero_iff.mp hdim
      have hcard : (realizedSigns f).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ => ?_
        rw [realizedSigns, Finset.mem_filter] at hs₁ hs₂
        obtain ⟨x₁, hx₁⟩ := hs₁.2
        obtain ⟨x₂, hx₂⟩ := hs₂.2
        have hxeq : x₁ = x₂ := Subsingleton.elim x₁ x₂
        subst hxeq
        funext j
        have h1 := hx₁ j
        have h2 := hx₂ j
        cases hs1j : s₁ j <;> cases hs2j : s₂ j
        · rfl
        · simp [hs1j] at h1; simp [hs2j] at h2; linarith
        · simp [hs1j] at h1; simp [hs2j] at h2; linarith
        · rfl
      simpa using hcard
    | succ d =>
      let f' : Fin m → (V →ᵃ[ℝ] ℝ) := fun j => f j.castSucc
      let g : V →ᵃ[ℝ] ℝ := f (Fin.last m)
      let A : Finset (Fin (m + 1) → Bool) :=
        (realizedSigns f).filter (fun s => s (Fin.last m) = true)
      let B : Finset (Fin (m + 1) → Bool) :=
        (realizedSigns f).filter (fun s => s (Fin.last m) = false)
      have hAB_union : realizedSigns f = A ∪ B := by
        ext s
        simp only [A, B, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hs
          cases hlast : s (Fin.last m)
          · exact Or.inr ⟨hs, rfl⟩
          · exact Or.inl ⟨hs, rfl⟩
        · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro s hA hB
        simp only [A, B, Finset.mem_filter] at hA hB
        rw [hA.2] at hB
        exact Bool.noConfusion hB.2
      have hsplit : (realizedSigns f).card = A.card + B.card := by
        rw [hAB_union, Finset.card_union_of_disjoint hAB_disj]
      let proj : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun s j => s j.castSucc
      have hA_inj : Set.InjOn proj A := by
        intro s₁ h₁ s₂ h₂ heq
        simp only [A, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
        funext j
        refine Fin.lastCases ?_ (fun i => congrFun heq i) j
        rw [h₁.2, h₂.2]
      have hB_inj : Set.InjOn proj B := by
        intro s₁ h₁ s₂ h₂ heq
        simp only [B, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
        funext j
        refine Fin.lastCases ?_ (fun i => congrFun heq i) j
        rw [h₁.2, h₂.2]
      let A' : Finset (Fin m → Bool) := A.image proj
      let B' : Finset (Fin m → Bool) := B.image proj
      have hA_card : A'.card = A.card := Finset.card_image_of_injOn hA_inj
      have hB_card : B'.card = B.card := Finset.card_image_of_injOn hB_inj
      have hA'_sub : A' ⊆ realizedSigns f' := by
        intro t ht
        rw [Finset.mem_image] at ht
        obtain ⟨s, hs, rfl⟩ := ht
        simp only [A, realizedSigns, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        obtain ⟨x, hx⟩ := hs.1
        exact ⟨x, fun j => hx j.castSucc⟩
      have hB'_sub : B' ⊆ realizedSigns f' := by
        intro t ht
        rw [Finset.mem_image] at ht
        obtain ⟨s, hs, rfl⟩ := ht
        simp only [B, realizedSigns, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        obtain ⟨x, hx⟩ := hs.1
        exact ⟨x, fun j => hx j.castSucc⟩
      have hunion_le : (A' ∪ B').card ≤ ∑ i ∈ Finset.range (d + 2), m.choose i := by
        have hsub : A' ∪ B' ⊆ realizedSigns f' := Finset.union_subset hA'_sub hB'_sub
        calc (A' ∪ B').card ≤ (realizedSigns f').card := Finset.card_le_card hsub
          _ ≤ ∑ i ∈ Finset.range (Module.finrank ℝ V + 1), m.choose i := ih V f'
          _ = ∑ i ∈ Finset.range (d + 2), m.choose i := by rw [hdim]
      have hinter_le : (A' ∩ B').card ≤ ∑ i ∈ Finset.range (d + 1), m.choose i := by
        by_cases hne : (A' ∩ B').Nonempty
        · obtain ⟨t₀, ht₀⟩ := hne
          rw [Finset.mem_inter] at ht₀
          obtain ⟨ht₀A, ht₀B⟩ := ht₀
          rw [Finset.mem_image] at ht₀A ht₀B
          obtain ⟨sPos, hsPos, _⟩ := ht₀A
          obtain ⟨sNeg, hsNeg, _⟩ := ht₀B
          simp only [A, B, realizedSigns, Finset.mem_filter, Finset.mem_univ, true_and] at hsPos hsNeg
          obtain ⟨xPos, hxPos⟩ := hsPos.1
          obtain ⟨xNeg, hxNeg⟩ := hsNeg.1
          have hgpos : 0 < g xPos := by
            have := hxPos (Fin.last m); rw [hsPos.2] at this; simpa [g] using this
          have hgneg : g xNeg < 0 := by
            have := hxNeg (Fin.last m); rw [hsNeg.2] at this; simpa [g] using this
          let u₀ : ℝ := (-g xNeg) / (g xPos - g xNeg)
          let x₀ : V := AffineMap.lineMap xNeg xPos u₀
          have hgx₀ : g x₀ = 0 := by
            dsimp [x₀]
            rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
            have hden : g xPos - g xNeg ≠ 0 := by linarith
            dsimp [u₀]
            field_simp
            ring
          have hglin_ne : g.linear ≠ 0 := by
            intro hzero
            have h1 := g.map_vadd xNeg (xPos - xNeg)
            simp only [vadd_eq_add, sub_add_cancel, hzero, LinearMap.zero_apply, zero_add] at h1
            linarith
          let K : Submodule ℝ V := LinearMap.ker g.linear
          have hrange_top : LinearMap.range g.linear = ⊤ := by
            have hne_bot : LinearMap.range g.linear ≠ ⊥ := by
              intro hbot
              apply hglin_ne
              ext v
              have : g.linear v ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ LinearMap.mem_range_self g.linear v
              simpa using this
            have hpos : 0 < Module.finrank ℝ (LinearMap.range g.linear) := by
              by_contra h0
              have hfin0 : Module.finrank ℝ (LinearMap.range g.linear) = 0 := by omega
              have hsub := Module.finrank_zero_iff.mp hfin0
              apply hne_bot
              rw [Submodule.eq_bot_iff]
              intro r hr
              exact congrArg Subtype.val (hsub.elim ⟨r, hr⟩ ⟨0, Submodule.zero_mem _⟩)
            have hle : Module.finrank ℝ (LinearMap.range g.linear) ≤ 1 := by
              simpa using Submodule.finrank_le (LinearMap.range g.linear)
            have heq1 : Module.finrank ℝ (LinearMap.range g.linear) = 1 := by omega
            exact Submodule.eq_top_of_finrank_eq (by simpa using heq1)
          have hKdim : Module.finrank ℝ K = d := by
            have hrk := LinearMap.finrank_range_add_finrank_ker g.linear
            rw [hrange_top, finrank_top, Module.finrank_self, hdim] at hrk
            dsimp [K]
            omega
          let shift : K →ᵃ[ℝ] V :=
            { toFun := fun v => (v : V) + x₀
              linear := K.subtype
              map_vadd' := fun p v => by
                simp only [vadd_eq_add, Submodule.coe_add, Submodule.coe_subtype]
                abel }
          let fK : Fin m → (K →ᵃ[ℝ] ℝ) := fun j => (f' j).comp shift
          have hsubK : A' ∩ B' ⊆ realizedSigns fK := by
            intro t ht
            rw [Finset.mem_inter] at ht
            obtain ⟨htA, htB⟩ := ht
            rw [Finset.mem_image] at htA htB
            obtain ⟨sa, hsa, hpa⟩ := htA
            obtain ⟨sb, hsb, hpb⟩ := htB
            simp only [A, B, realizedSigns, Finset.mem_filter, Finset.mem_univ, true_and] at hsa hsb ⊢
            obtain ⟨xa, hxa⟩ := hsa.1
            obtain ⟨xb, hxb⟩ := hsb.1
            have hga : 0 < g xa := by
              have := hxa (Fin.last m); rw [hsa.2] at this; simpa [g] using this
            have hgb : g xb < 0 := by
              have := hxb (Fin.last m); rw [hsb.2] at this; simpa [g] using this
            let u : ℝ := (-g xb) / (g xa - g xb)
            have hu0 : 0 < u := div_pos (by linarith) (by linarith)
            have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            let y : V := AffineMap.lineMap xb xa u
            have hgy : g y = 0 := by
              dsimp [y]
              rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
              have hden : g xa - g xb ≠ 0 := by linarith
              dsimp [u]
              field_simp
              ring
            have hyK : y - x₀ ∈ K := by
              change g.linear (y - x₀) = 0
              have h1 := g.map_vadd x₀ (y - x₀)
              simp only [vadd_eq_add, sub_add_cancel] at h1
              linarith
            refine ⟨⟨y - x₀, hyK⟩, fun j => ?_⟩
            have hfj : fK j ⟨y - x₀, hyK⟩ = (1 - u) * f' j xb + u * f' j xa := by
              have hsy : shift ⟨y - x₀, hyK⟩ = y := by
                change (y - x₀) + x₀ = y
                abel
              change f' j (shift ⟨y - x₀, hyK⟩) = _
              rw [hsy]
              dsimp [y]
              rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
              ring
            rw [hfj]
            have ha := hxa j.castSucc
            have hb := hxb j.castSucc
            have hta : sa j.castSucc = t j := congrFun hpa j
            have htb : sb j.castSucc = t j := congrFun hpb j
            rw [hta] at ha
            rw [htb] at hb
            cases htjj : t j
            · simp only [htjj, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
              change f' j xa < 0 at ha
              change f' j xb < 0 at hb
              nlinarith
            · simp only [htjj, ↓reduceIte] at ha hb ⊢
              change 0 < f' j xa at ha
              change 0 < f' j xb at hb
              nlinarith
          calc (A' ∩ B').card ≤ (realizedSigns fK).card := Finset.card_le_card hsubK
            _ ≤ ∑ i ∈ Finset.range (Module.finrank ℝ K + 1), m.choose i := ih K fK
            _ = ∑ i ∈ Finset.range (d + 1), m.choose i := by rw [hKdim]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty]
          exact Nat.zero_le _
      rw [hsplit, ← hA_card, ← hB_card, ← Finset.card_union_add_card_inter, sum_choose_succ_eq]
      exact Nat.add_le_add hunion_le hinter_le

lemma exists_affineMap_zero_iff_mem_affineSpan {d : ℕ} (hd : 1 ≤ d)
    (T : Finset (Fin d → ℝ)) (hcard : T.card = d)
    (hind : AffineIndependent ℝ (fun p : T => (p : Fin d → ℝ))) :
    ∃ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ,
      ∀ x : Fin d → ℝ, f x = 0 ↔ x ∈ affineSpan ℝ (T : Set (Fin d → ℝ)) := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀⟩ := hne
  let W : Submodule ℝ (Fin d → ℝ) := vectorSpan ℝ (T : Set (Fin d → ℝ))
  have hrange : Set.range (fun p : T => (p : Fin d → ℝ)) = (T : Set (Fin d → ℝ)) := by
    ext x; simp
  have hWdim : Module.finrank ℝ W = d - 1 := by
    have hcardT : Fintype.card T = (d - 1) + 1 := by
      rw [Fintype.card_coe, hcard]; omega
    have hfin := hind.finrank_vectorSpan hcardT
    rw [hrange] at hfin
    exact hfin
  have hQdim : Module.finrank ℝ ((Fin d → ℝ) ⧸ W) = 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank W
    rw [hWdim, Module.finrank_fin_fun] at hadd
    omega
  let e : ((Fin d → ℝ) ⧸ W) ≃ₗ[ℝ] ℝ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hQdim, Module.finrank_self])
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ := e.toLinearMap.comp W.mkQ
  let f : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun x => L (x - p₀)
      linear := L
      map_vadd' := fun p v => by
        simp only [vadd_eq_add]
        have : v + p - p₀ = v + (p - p₀) := by abel
        rw [this, map_add] }
  refine ⟨f, fun x => ?_⟩
  have hker : L (x - p₀) = 0 ↔ x - p₀ ∈ W := by
    change e (W.mkQ (x - p₀)) = 0 ↔ x - p₀ ∈ W
    rw [LinearEquiv.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero W
  have haff : x - p₀ ∈ W ↔ x ∈ affineSpan ℝ (T : Set (Fin d → ℝ)) := by
    have hp₀_mem : p₀ ∈ affineSpan ℝ (T : Set (Fin d → ℝ)) :=
      subset_affineSpan ℝ (T : Set (Fin d → ℝ)) hp₀
    have hdir : (affineSpan ℝ (T : Set (Fin d → ℝ))).direction = W :=
      direction_affineSpan ℝ (T : Set (Fin d → ℝ))
    rw [← hdir]
    simpa [vsub_eq_sub] using AffineSubspace.vsub_right_mem_direction_iff_mem hp₀_mem x
  exact hker.trans haff

lemma mem_convexHull_iff_of_same_signs {d : ℕ} (S : Finset (Fin d → ℝ))
    (hcard : S.card = d + 1)
    (hind : AffineIndependent ℝ (fun p : S => (p : Fin d → ℝ)))
    (f : S → ((Fin d → ℝ) →ᵃ[ℝ] ℝ))
    (hf : ∀ v : S, ∀ z : Fin d → ℝ,
      f v z = 0 ↔ z ∈ affineSpan ℝ ((S.erase (v : Fin d → ℝ) : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))
    (x y : Fin d → ℝ)
    (hx0 : ∀ v : S, f v x ≠ 0)
    (hy0 : ∀ v : S, f v y ≠ 0)
    (hsign : ∀ v : S, 0 < f v x ↔ 0 < f v y) :
    x ∈ convexHull ℝ (S : Set (Fin d → ℝ)) ↔ y ∈ convexHull ℝ (S : Set (Fin d → ℝ)) := by
  have hrange : Set.range (fun p : S => (p : Fin d → ℝ)) = (S : Set (Fin d → ℝ)) := by
    ext z; simp
  have hcardS : Fintype.card S = d + 1 := by rw [Fintype.card_coe, hcard]
  have hspan_top : affineSpan ℝ (S : Set (Fin d → ℝ)) = ⊤ := by
    have hfin := hind.finrank_vectorSpan hcardS
    rw [hrange] at hfin
    have hdir_top : (affineSpan ℝ (S : Set (Fin d → ℝ))).direction = ⊤ := by
      rw [direction_affineSpan]
      exact Submodule.eq_top_of_finrank_eq (by rw [hfin, Module.finrank_fin_fun])
    rw [eq_top_iff]
    intro z _
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hv₀_mem : v₀ ∈ affineSpan ℝ (S : Set (Fin d → ℝ)) := subset_affineSpan ℝ _ hv₀
    have hsub : z -ᵥ v₀ ∈ (affineSpan ℝ (S : Set (Fin d → ℝ))).direction := by
      rw [hdir_top]; trivial
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hv₀_mem z).mp hsub
  have hfv_ne_all : ∀ v : S, f v v ≠ 0 := by
    intro v h0
    have hv_in : (v : Fin d → ℝ) ∈
        affineSpan ℝ ((S.erase (v : Fin d → ℝ) : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) :=
      (hf v v).mp h0
    have hset : ((S.erase (v : Fin d → ℝ) : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) =
        (fun p : S => (p : Fin d → ℝ)) '' (Set.univ \ {v}) := by
      ext p
      simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_image, Set.mem_diff, Set.mem_univ,
        Set.mem_singleton_iff, true_and]
      constructor
      · rintro ⟨hne, hp⟩
        exact ⟨⟨p, hp⟩, fun h => hne (congrArg Subtype.val h), rfl⟩
      · rintro ⟨⟨p, hp⟩, hne, rfl⟩
        exact ⟨fun h => hne (Subtype.ext h), hp⟩
    rw [hset] at hv_in
    exact hind.notMem_affineSpan_sdiff v Set.univ hv_in
  have hchar : ∀ z : Fin d → ℝ, (∀ v : S, f v z ≠ 0) →
      (z ∈ convexHull ℝ (S : Set (Fin d → ℝ)) ↔ ∀ v : S, 0 < f v z * f v v) := by
    intro z hz0
    have hz_span : z ∈ affineSpan ℝ (Set.range (fun p : S => (p : Fin d → ℝ))) := by
      rw [hrange, hspan_top]; trivial
    obtain ⟨w, hw1, hwx⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hz_span
    have hfv : ∀ v : S, f v z = w v * f v v := by
      intro v
      rw [hwx, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw1 (0 : Fin d → ℝ)]
      rw [AffineMap.map_vadd]
      simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add,
        map_sum, map_smul, smul_eq_mul]
      have hlin_eq : ∀ u : S, (f v).linear (u : Fin d → ℝ) = f v u - f v 0 := by
        intro u
        have h1 := (f v).map_vadd (0 : Fin d → ℝ) (u : Fin d → ℝ)
        simp only [vadd_eq_add, add_zero] at h1
        linarith
      simp_rw [hlin_eq]
      have hsplit : ∑ u : S, w u * (f v u - f v 0) =
          (∑ u : S, w u * f v u) - (∑ u : S, w u) * f v 0 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hsplit, hw1, one_mul, sub_add_cancel]
      rw [Finset.sum_eq_single v]
      · intro u _ huv
        have hu_mem : (u : Fin d → ℝ) ∈ (S.erase (v : Fin d → ℝ) : Finset (Fin d → ℝ)) := by
          rw [Finset.mem_erase]
          exact ⟨fun h => huv (Subtype.ext h), u.2⟩
        have hzero : f v u = 0 := (hf v u).mpr (subset_affineSpan ℝ _ hu_mem)
        rw [hzero, mul_zero]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    constructor
    · intro hz_conv
      rw [← hrange, convexHull_range_eq_exists_affineCombination] at hz_conv
      obtain ⟨s, w', hw'0, hw'1, hw'eq⟩ := hz_conv
      let w'' : S → ℝ := (s : Set S).indicator w'
      have hw''1 : ∑ u ∈ Finset.univ, w'' u = 1 := by
        change ∑ u ∈ Finset.univ, (s : Set S).indicator w' u = 1
        rw [← Finset.sum_indicator_subset w' s.subset_univ] at hw'1
        exact hw'1
      have hw''eq : Finset.univ.affineCombination ℝ (fun p : S => (p : Fin d → ℝ)) w'' =
          s.affineCombination ℝ (fun p : S => (p : Fin d → ℝ)) w' := by
        change Finset.univ.affineCombination ℝ (fun p : S => (p : Fin d → ℝ)) ((s : Set S).indicator w') = _
        exact (Finset.affineCombination_indicator_subset w' (fun p : S => (p : Fin d → ℝ)) s.subset_univ).symm
      have hw_eq : w = w'' := by
        have hcomb : Finset.univ.affineCombination ℝ (fun p : S => (p : Fin d → ℝ)) w =
            Finset.univ.affineCombination ℝ (fun p : S => (p : Fin d → ℝ)) w'' := by
          rw [hw''eq, hw'eq, hwx]
        have hsum0 : ∑ u ∈ (Finset.univ : Finset S), (w u - w'' u) = 0 := by
          rw [Finset.sum_sub_distrib, hw1, hw''1, sub_self]
        have hwvsub : Finset.univ.weightedVSub (fun p : S => (p : Fin d → ℝ)) (fun u => w u - w'' u) = 0 := by
          rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw1 (0 : Fin d → ℝ),
            Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw''1 (0 : Fin d → ℝ)] at hcomb
          simp only [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum0 (0 : Fin d → ℝ),
            Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero] at hcomb ⊢
          have hsub_sum : ∑ u : S, (w u - w'' u) • (u : Fin d → ℝ) =
              (∑ u : S, w u • (u : Fin d → ℝ)) - (∑ u : S, w'' u • (u : Fin d → ℝ)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun u _ => sub_smul (w u) (w'' u) (u : Fin d → ℝ)
          rw [hsub_sum, hcomb, sub_self]
        have hzero := hind Finset.univ (fun u => w u - w'' u) hsum0 hwvsub
        funext u
        have := hzero u (Finset.mem_univ u)
        linarith
      intro v
      have hwv_nonneg : 0 ≤ w v := by
        rw [hw_eq]
        by_cases hv : v ∈ s
        · simpa [w'', hv] using hw'0 v hv
        · simp [w'', hv]
      have hwv_ne : w v ≠ 0 := by
        intro hw0
        have := hfv v
        rw [hw0, zero_mul] at this
        exact hz0 v this
      have hwv_pos : 0 < w v := lt_of_le_of_ne hwv_nonneg (Ne.symm hwv_ne)
      rw [hfv v]
      have hsq : 0 < f v v * f v v := mul_self_pos.mpr (hfv_ne_all v)
      nlinarith
    · intro hpos
      have hw_nonneg : ∀ v ∈ (Finset.univ : Finset S), 0 ≤ w v := by
        intro v _
        have h1 := hpos v
        rw [hfv v] at h1
        have hsq : 0 < f v v * f v v := mul_self_pos.mpr (hfv_ne_all v)
        nlinarith
      rw [hwx, ← hrange, convexHull_range_eq_exists_affineCombination]
      exact ⟨Finset.univ, w, hw_nonneg, hw1, rfl⟩
  rw [hchar x hx0, hchar y hy0]
  refine forall_congr' fun v => ?_
  have hne_v : f v v ≠ 0 := hfv_ne_all v
  rcases lt_or_gt_of_ne hne_v with hvneg | hvpos
  · constructor
    · intro hx
      have hxn : f v x < 0 := by nlinarith
      have hyn : f v y < 0 := lt_of_le_of_ne (not_lt.mp (fun h => by linarith [(hsign v).mpr h])) (hy0 v)
      nlinarith
    · intro hy
      have hyn : f v y < 0 := by nlinarith
      have hxn : f v x < 0 := lt_of_le_of_ne (not_lt.mp (fun h => by linarith [(hsign v).mp h])) (hx0 v)
      nlinarith
  · constructor
    · intro hx
      have hxp : 0 < f v x := by nlinarith
      have hyp : 0 < f v y := (hsign v).mp hxp
      nlinarith
    · intro hy
      have hyp : 0 < f v y := by nlinarith
      have hxp : 0 < f v x := (hsign v).mpr hyp
      nlinarith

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
      ext i
      fin_cases i
      have : x 0 = a 0 := le_antisymm (hxb.trans heq.symm.le) hax
      simp [this]
    · refine ⟨(x 0 - a 0) / (b 0 - a 0), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      ext i
      fin_cases i
      have hne : b 0 - a 0 ≠ 0 := by linarith
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_zero]
      field_simp
      ring

theorem prove_claim_2 : claim_2 := by
  intro d n hd hn P hPcard hgp
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨n, fun i => {x : Fin 1 → ℝ |
      x ∉ P ∧
      if (i : ℕ) = 0 then
        (P.filter (fun p => p 0 < x 0)).card = 0 ∨ (P.filter (fun p => p 0 < x 0)).card = n
      else
        (P.filter (fun p => p 0 < x 0)).card = (i : ℕ)},
      by simp, ?_, ?_⟩
    · intro x hx
      have hxnot : x ∉ P := by
        intro hxP
        have hmem : ({x} : Finset (Fin 1 → ℝ)) ∈ P.powersetCard 1 := by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.singleton_subset_iff.mpr hxP, Finset.card_singleton x⟩
        exact hx {x} hmem (subset_affineSpan ℝ _ (by simp))
      let c := (P.filter (fun p => p 0 < x 0)).card
      have hc_le : c ≤ n := by
        calc c ≤ P.card := Finset.card_filter_le _ _
          _ = n := hPcard
      by_cases hc0 : c = 0 ∨ c = n
      · refine ⟨⟨0, by omega⟩, hxnot, ?_⟩
        simpa [c] using hc0
      · have hclt : c < n := by omega
        have hcne : c ≠ 0 := by omega
        refine ⟨⟨c, hclt⟩, hxnot, ?_⟩
        simp [hcne, c]
    · intro i x y hx hy S hS
      rw [Finset.mem_powersetCard] at hS
      obtain ⟨hSP, hScard⟩ := hS
      rw [Finset.card_eq_two] at hScard
      obtain ⟨a, b, hab_ne, rfl⟩ := hScard
      have haP : a ∈ P := hSP (by simp)
      have hbP : b ∈ P := hSP (by simp)
      have hmem_iff : ∀ u v : Fin 1 → ℝ, u 0 ≤ v 0 → ∀ z : Fin 1 → ℝ, z ∉ P → u ∈ P → v ∈ P →
          (z ∈ convexHull ℝ ({u, v} : Set (Fin 1 → ℝ)) ↔ u 0 < z 0 ∧ ¬ v 0 < z 0) := by
        intro u v huv z hzP huP hvP
        rw [mem_convexHull_pair_dim1 huv]
        have hzu : z 0 ≠ u 0 := fun h => hzP (by
          have : z = u := by ext k; fin_cases k; exact h
          rwa [this])
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨lt_of_le_of_ne h1 (Ne.symm hzu), not_lt.mpr h2⟩
        · intro ⟨h1, h2⟩
          exact ⟨h1.le, not_lt.mp h2⟩
      have hpair_iff : ∀ u v : Fin 1 → ℝ, u 0 ≤ v 0 → u ∈ P → v ∈ P →
          (x ∈ convexHull ℝ ({u, v} : Set (Fin 1 → ℝ)) ↔
           y ∈ convexHull ℝ ({u, v} : Set (Fin 1 → ℝ))) := by
        intro u v huv huP hvP
        rw [hmem_iff u v huv x hx.1 huP hvP, hmem_iff u v huv y hy.1 huP hvP]
        have hx2 := hx.2
        have hy2 := hy.2
        by_cases hi0 : (i : ℕ) = 0
        · simp only [hi0, ↓reduceIte] at hx2 hy2
          have hnot : ∀ z : Fin 1 → ℝ,
              ((P.filter (fun p => p 0 < z 0)).card = 0 ∨
               (P.filter (fun p => p 0 < z 0)).card = n) →
              ¬ (u 0 < z 0 ∧ ¬ v 0 < z 0) := by
            rintro z (h0 | hn') ⟨hu, hv⟩
            · have hmem : u ∈ P.filter (fun p => p 0 < z 0) :=
                Finset.mem_filter.mpr ⟨huP, hu⟩
              have hpos : 0 < (P.filter (fun p => p 0 < z 0)).card :=
                Finset.card_pos.mpr ⟨u, hmem⟩
              omega
            · have heq : P.filter (fun p => p 0 < z 0) = P :=
                Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hPcard, hn'])
              have hvmem : v ∈ P.filter (fun p => p 0 < z 0) := by
                rw [heq]; exact hvP
              exact hv (Finset.mem_filter.mp hvmem).2
          exact iff_of_false (hnot x hx2) (hnot y hy2)
        · simp only [hi0, ↓reduceIte] at hx2 hy2
          have hceq : (P.filter (fun p => p 0 < x 0)).card = (P.filter (fun p => p 0 < y 0)).card :=
            hx2.trans hy2.symm
          have hfeq : P.filter (fun p => p 0 < x 0) = P.filter (fun p => p 0 < y 0) := by
            rcases le_total (x 0) (y 0) with hxy | hyx
            · exact Finset.eq_of_subset_of_card_le
                (fun p hp => by
                  simp only [Finset.mem_filter] at hp ⊢
                  exact ⟨hp.1, lt_of_lt_of_le hp.2 hxy⟩)
                hceq.ge
            · exact (Finset.eq_of_subset_of_card_le
                (fun p hp => by
                  simp only [Finset.mem_filter] at hp ⊢
                  exact ⟨hp.1, lt_of_lt_of_le hp.2 hyx⟩)
                hceq.le).symm
          have hu_iff : u 0 < x 0 ↔ u 0 < y 0 := by
            have := Finset.ext_iff.mp hfeq u
            simpa [huP] using this
          have hv_iff : v 0 < x 0 ↔ v 0 < y 0 := by
            have := Finset.ext_iff.mp hfeq v
            simpa [hvP] using this
          rw [hu_iff, hv_iff]
      simp only [Finset.coe_insert, Finset.coe_singleton]
      rcases le_total (a 0) (b 0) with hab | hba
      · exact hpair_iff a b hab haP hbP
      · rw [Set.pair_comm]
        exact hpair_iff b a hba hbP haP
  · have hd2 : 2 ≤ d := by omega
    let Hset : Finset (Finset (Fin d → ℝ)) := P.powersetCard d
    let m : ℕ := Hset.card
    have hm_eq : m = n.choose d := by
      dsimp [m, Hset]
      rw [Finset.card_powersetCard, hPcard]
    let eH : Fin m ≃ Hset := (Finset.equivFin Hset).symm
    have hex_f : ∀ T : Hset, ∃ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ,
        ∀ x : Fin d → ℝ, f x = 0 ↔ x ∈ affineSpan ℝ ((T : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
      intro T
      have hT := Finset.mem_powersetCard.mp T.2
      exact exists_affineMap_zero_iff_mem_affineSpan hd T.1 hT.2 (hgp T.1 hT.1 (by omega))
    choose fH hfH using hex_f
    let f : Fin m → ((Fin d → ℝ) →ᵃ[ℝ] ℝ) := fun j => fH (eH j)
    let sigSet : Finset (Fin m → Bool) := realizedSigns f
    have hsigCard : sigSet.card ≤ n ^ (d ^ 2) := by
      calc sigSet.card
          ≤ ∑ i ∈ Finset.range (Module.finrank ℝ (Fin d → ℝ) + 1), m.choose i :=
            card_realizedSigns_le m (Fin d → ℝ) f
        _ = ∑ i ∈ Finset.range (d + 1), (n.choose d).choose i := by
            rw [Module.finrank_fin_fun, hm_eq]
        _ ≤ n ^ (d ^ 2) := sum_choose_powersetCard_le hd2 hn
    let eSig : Fin sigSet.card ≃ sigSet := (Finset.equivFin sigSet).symm
    refine ⟨sigSet.card, fun i => {x : Fin d → ℝ |
      ∀ j : Fin m, if (eSig i).1 j then 0 < f j x else f j x < 0},
      hsigCard, ?_, ?_⟩
    · intro x hx
      let s : Fin m → Bool := fun j => decide (0 < f j x)
      have hs_real : ∀ j : Fin m, if s j then 0 < f j x else f j x < 0 := by
        intro j
        have hne : f j x ≠ 0 := by
          intro h0
          have hmem := (hfH (eH j) x).mp h0
          exact hx (eH j).1 (eH j).2 hmem
        dsimp [s]
        by_cases hpos : 0 < f j x
        · simp [hpos]
        · simp [hpos]
          exact lt_of_le_of_ne (not_lt.mp hpos) hne
      have hs_mem : s ∈ sigSet := by
        dsimp [sigSet, realizedSigns]
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, x, hs_real⟩
      refine ⟨eSig.symm ⟨s, hs_mem⟩, ?_⟩
      simpa using hs_real
    · intro i x y hx hy S hS
      rw [Finset.mem_powersetCard] at hS
      obtain ⟨hSP, hScard⟩ := hS
      have hSind : AffineIndependent ℝ (fun p : S => (p : Fin d → ℝ)) :=
        hgp S hSP (by omega)
      have hfac_mem : ∀ v : S, S.erase (v : Fin d → ℝ) ∈ Hset := by
        intro v
        rw [Finset.mem_powersetCard]
        refine ⟨(Finset.erase_subset _ _).trans hSP, ?_⟩
        rw [Finset.card_erase_of_mem v.2, hScard]
        omega
      let fS : S → ((Fin d → ℝ) →ᵃ[ℝ] ℝ) := fun v => fH ⟨S.erase (v : Fin d → ℝ), hfac_mem v⟩
      refine mem_convexHull_iff_of_same_signs S hScard hSind fS
        (fun v z => hfH ⟨S.erase (v : Fin d → ℝ), hfac_mem v⟩ z) x y ?_ ?_ ?_
      · intro v
        let j : Fin m := eH.symm ⟨S.erase (v : Fin d → ℝ), hfac_mem v⟩
        have hxj := hx j
        have hfj : f j x = fS v x := by dsimp [f, fS, j]; simp
        rw [← hfj]
        cases hsig : (eSig i).1 j <;> simp [hsig] at hxj <;> linarith
      · intro v
        let j : Fin m := eH.symm ⟨S.erase (v : Fin d → ℝ), hfac_mem v⟩
        have hyj := hy j
        have hfj : f j y = fS v y := by dsimp [f, fS, j]; simp
        rw [← hfj]
        cases hsig : (eSig i).1 j <;> simp [hsig] at hyj <;> linarith
      · intro v
        let j : Fin m := eH.symm ⟨S.erase (v : Fin d → ℝ), hfac_mem v⟩
        have hxj := hx j
        have hyj := hy j
        have hfjx : f j x = fS v x := by dsimp [f, fS, j]; simp
        have hfjy : f j y = fS v y := by dsimp [f, fS, j]; simp
        rw [← hfjx, ← hfjy]
        cases hsig : (eSig i).1 j <;> simp [hsig] at hxj hyj
        · exact ⟨fun h => by linarith, fun h => by linarith⟩
        · exact ⟨fun _ => hyj, fun _ => hxj⟩

end Audit.A3253
