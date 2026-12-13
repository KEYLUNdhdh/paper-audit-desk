import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A2798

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

/-- Lemma 9.3 (number of regions with identical containing-simplex collection, as printed). -/
def claim_2 : Prop :=
  ∀ (d n : ℕ) (P : Finset (Fin d → ℝ)), P.card = n →
    ∃ (k : ℕ) (R : Fin k → Set (Fin d → ℝ)),
      k ≤ n ^ (d ^ 2) ∧
      (∀ x : Fin d → ℝ, ∃ i : Fin k, x ∈ R i) ∧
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

/-! Refutation of claim_2 (Lemma 9.3) -/

def pt1 (a : ℝ) : Fin 1 → ℝ := fun _ => a

lemma pt1_inj : Function.Injective pt1 := by
  intro a b h
  exact congrFun h 0

lemma mem_convexHull_pair_pt1 {a b x : ℝ} (hab : a ≤ b) :
    pt1 x ∈ convexHull ℝ ({pt1 a, pt1 b} : Set (Fin 1 → ℝ)) ↔ a ≤ x ∧ x ≤ b := by
  rw [convexHull_pair, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, htx⟩
    have h0 : (1 - t) * a + t * b = x := by
      have := congrFun htx 0
      simpa [pt1] using this
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
      ext i
      have : x = a := le_antisymm hxb hax
      simp [pt1, this]
    · refine ⟨(x - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      ext i
      have hne : b - a ≠ 0 := by linarith
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pt1]
      field_simp
      ring

theorem refute_claim_2 : ¬ claim_2 := by
  intro hclaim
  let P : Finset (Fin 1 → ℝ) := {pt1 0, pt1 1, pt1 2}
  have h01 : pt1 0 ≠ pt1 1 := fun h => by have := pt1_inj h; norm_num at this
  have h02 : pt1 0 ≠ pt1 2 := fun h => by have := pt1_inj h; norm_num at this
  have h12 : pt1 1 ≠ pt1 2 := fun h => by have := pt1_inj h; norm_num at this
  have hPcard : P.card = 3 := by
    simp [P, h01, h02, h12]
  obtain ⟨k, R, hk, hcov, hsame⟩ := hclaim 1 3 P hPcard
  have hk_lt : k < 4 := by
    have : 3 ^ (1 ^ 2) = 3 := by norm_num
    omega
  let q : Fin 4 → (Fin 1 → ℝ) :=
    fun j => if j = 0 then pt1 (-1) else if j = 1 then pt1 (1 / 2) else if j = 2 then pt1 1 else pt1 (3 / 2)
  choose f hf using fun j : Fin 4 => hcov (q j)
  obtain ⟨j₁, j₂, hne, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simp [hk_lt])
  have hS01 : ({pt1 0, pt1 1} : Finset (Fin 1 → ℝ)) ∈ P.powersetCard (1 + 1) := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair h01⟩
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hS12 : ({pt1 1, pt1 2} : Finset (Fin 1 → ℝ)) ∈ P.powersetCard (1 + 1) := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair h12⟩
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hiff01 := hsame (f j₁) (q j₁) (q j₂) (hf j₁) (hfeq ▸ hf j₂) _ hS01
  have hiff12 := hsame (f j₁) (q j₁) (q j₂) (hf j₁) (hfeq ▸ hf j₂) _ hS12
  simp only [Finset.coe_insert, Finset.coe_singleton] at hiff01 hiff12
  have hc01 : ∀ x : ℝ, pt1 x ∈ convexHull ℝ ({pt1 0, pt1 1} : Set (Fin 1 → ℝ)) ↔
      0 ≤ x ∧ x ≤ 1 := fun _ => mem_convexHull_pair_pt1 (by norm_num)
  have hc12 : ∀ x : ℝ, pt1 x ∈ convexHull ℝ ({pt1 1, pt1 2} : Set (Fin 1 → ℝ)) ↔
      1 ≤ x ∧ x ≤ 2 := fun _ => mem_convexHull_pair_pt1 (by norm_num)
  have hq0 : q 0 = pt1 (-1) := rfl
  have hq1 : q 1 = pt1 (1 / 2) := rfl
  have hq2 : q 2 = pt1 1 := rfl
  have hq3 : q 3 = pt1 (3 / 2) := rfl
  fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hq0, hq1, hq2, hq3, hc01, hc12] at hiff01 hiff12 ⊢
  · exact hne rfl
  · norm_num at hiff01
  · norm_num at hiff01
  · norm_num at hiff12
  · norm_num at hiff01
  · exact hne rfl
  · norm_num at hiff12
  · norm_num at hiff01
  · norm_num at hiff01
  · norm_num at hiff12
  · exact hne rfl
  · norm_num at hiff01
  · norm_num at hiff12
  · norm_num at hiff01
  · norm_num at hiff01
  · exact hne rfl

end Audit.A2798
