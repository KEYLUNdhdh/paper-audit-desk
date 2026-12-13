import Mathlib

set_option autoImplicit false

namespace Audit.A3069

open scoped Classical BigOperators Topology NNReal ENNReal
open MeasureTheory Filter Set

-- ============================================================================
-- Shared definitions for Section 2.2 (Mutual Information)
-- ============================================================================

structure FinMeasPartition (X : Type*) [MeasurableSpace X] where
  card : ℕ
  parts : Fin card → Set X
  measurable : ∀ i, MeasurableSet (parts i)
  pairwise_disjoint : Pairwise (fun i j => Disjoint (parts i) (parts j))
  cover : (⋃ i, parts i) = Set.univ

noncomputable def mutualInfoPart {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure Ω) (Xrv : Ω → X) (Yrv : Ω → Y)
    (A : FinMeasPartition X) (B : FinMeasPartition Y) : ℝ :=
  ∑ i : Fin A.card, ∑ j : Fin B.card,
    let pxy := μ.real (Xrv ⁻¹' A.parts i ∩ Yrv ⁻¹' B.parts j)
    let px := μ.real (Xrv ⁻¹' A.parts i)
    let py := μ.real (Yrv ⁻¹' B.parts j)
    pxy * Real.logb 2 (pxy / (px * py))

noncomputable def mutualInfo {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure Ω) (Xrv : Ω → X) (Yrv : Ω → Y) : ENNReal :=
  ⨆ (A : FinMeasPartition X) (B : FinMeasPartition Y),
    ENNReal.ofReal (mutualInfoPart μ Xrv Yrv A B)

noncomputable def mutualInfoFin {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    (μ : Measure Ω) (Xrv : Ω → X) (Yrv : Ω → Y) : ℝ :=
  ∑ x : X, ∑ y : Y,
    let pxy := μ.real {ω | Xrv ω = x ∧ Yrv ω = y}
    let px := μ.real {ω | Xrv ω = x}
    let py := μ.real {ω | Yrv ω = y}
    pxy * Real.logb 2 (pxy / (px * py))

noncomputable def mutualInfoPMF {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y,
    let pxy := μ x * ν x y
    let py := ∑ x' : X, μ x' * ν x' y
    pxy * Real.logb 2 (pxy / (μ x * py))

-- Helper lemmas for log-sum inequality and discrete mutual information

private lemma log_div_ge_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log (a / b) ≥ a - b := by
  have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have h2 : Real.log (a / b) = -Real.log (b / a) := by
    rw [← Real.log_inv, inv_div]
  have h3 : a * Real.log (a / b) = -a * Real.log (b / a) := by rw [h2]; ring
  have h4 : a * (b / a - 1) = b - a := by field_simp
  nlinarith

private lemma logb_sum_ineq_two {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (h1 : a₁ > 0 → b₁ > 0) (h2 : a₂ > 0 → b₂ > 0) :
    (a₁ + a₂) * Real.logb 2 ((a₁ + a₂) / (b₁ + b₂)) ≤
      a₁ * Real.logb 2 (a₁ / b₁) + a₂ * Real.logb 2 (a₂ / b₂) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb, ← mul_div_assoc]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hlog2.le
  rcases eq_or_lt_of_le ha₁ with rfl | ha₁_pos
  · simp only [zero_add, zero_mul]
    rcases eq_or_lt_of_le ha₂ with rfl | ha₂_pos
    · simp
    · have hb₂_pos : 0 < b₂ := h2 ha₂_pos
      apply mul_le_mul_of_nonneg_left _ ha₂_pos.le
      apply Real.log_le_log (div_pos ha₂_pos (add_pos_of_nonneg_of_pos hb₁ hb₂_pos))
      exact div_le_div_of_nonneg_left ha₂_pos.le hb₂_pos (le_add_of_nonneg_left hb₁)
  · rcases eq_or_lt_of_le ha₂ with rfl | ha₂_pos
    · simp only [add_zero, zero_mul]
      have hb₁_pos : 0 < b₁ := h1 ha₁_pos
      apply mul_le_mul_of_nonneg_left _ ha₁_pos.le
      apply Real.log_le_log (div_pos ha₁_pos (add_pos_of_pos_of_nonneg hb₁_pos hb₂))
      exact div_le_div_of_nonneg_left ha₁_pos.le hb₁_pos (le_add_of_nonneg_right hb₂)
    · have hb₁_pos : 0 < b₁ := h1 ha₁_pos
      have hb₂_pos : 0 < b₂ := h2 ha₂_pos
      have hab_pos : 0 < a₁ + a₂ := add_pos ha₁_pos ha₂_pos
      have hbb_pos : 0 < b₁ + b₂ := add_pos hb₁_pos hb₂_pos
      have t1 : a₁ * Real.log (a₁ / b₁) - a₁ * Real.log ((a₁ + a₂) / (b₁ + b₂))
          = a₁ * Real.log ((a₁ * (b₁ + b₂)) / (b₁ * (a₁ + a₂))) := by
        rw [← mul_sub, ← Real.log_div (div_pos ha₁_pos hb₁_pos).ne' (div_pos hab_pos hbb_pos).ne']
        congr 1; field_simp
      have t2 : a₂ * Real.log (a₂ / b₂) - a₂ * Real.log ((a₁ + a₂) / (b₁ + b₂))
          = a₂ * Real.log ((a₂ * (b₁ + b₂)) / (b₂ * (a₁ + a₂))) := by
        rw [← mul_sub, ← Real.log_div (div_pos ha₂_pos hb₂_pos).ne' (div_pos hab_pos hbb_pos).ne']
        congr 1; field_simp
      have g1 : a₁ * Real.log ((a₁ * (b₁ + b₂)) / (b₁ * (a₁ + a₂))) ≥
          a₁ - b₁ * (a₁ + a₂) / (b₁ + b₂) := by
        have hpos : 0 < b₁ * (a₁ + a₂) / (b₁ + b₂) := div_pos (mul_pos hb₁_pos hab_pos) hbb_pos
        have := log_div_ge_sub ha₁_pos hpos
        have heq : a₁ / (b₁ * (a₁ + a₂) / (b₁ + b₂)) = a₁ * (b₁ + b₂) / (b₁ * (a₁ + a₂)) := by
          field_simp
        rwa [heq] at this
      have g2 : a₂ * Real.log ((a₂ * (b₁ + b₂)) / (b₂ * (a₁ + a₂))) ≥
          a₂ - b₂ * (a₁ + a₂) / (b₁ + b₂) := by
        have hpos : 0 < b₂ * (a₁ + a₂) / (b₁ + b₂) := div_pos (mul_pos hb₂_pos hab_pos) hbb_pos
        have := log_div_ge_sub ha₂_pos hpos
        have heq : a₂ / (b₂ * (a₁ + a₂) / (b₁ + b₂)) = a₂ * (b₁ + b₂) / (b₂ * (a₁ + a₂)) := by
          field_simp
        rwa [heq] at this
      have hsum : (a₁ - b₁ * (a₁ + a₂) / (b₁ + b₂)) + (a₂ - b₂ * (a₁ + a₂) / (b₁ + b₂)) = 0 := by
        field_simp; ring
      linarith

private lemma logb_sum_ineq_finset {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, 0 < a i → 0 < b i) :
    (∑ i ∈ s, a i) * Real.logb 2 ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.logb 2 (a i / b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    have ha_x : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hb_x : 0 ≤ b x := hb x (Finset.mem_insert_self x s)
    have ha_s : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hb_s : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have h1 : a x > 0 → b x > 0 := hab x (Finset.mem_insert_self x s)
    have h2 : ∑ i ∈ s, a i > 0 → ∑ i ∈ s, b i > 0 := by
      intro hpos
      have ⟨i, hi, hai⟩ : ∃ i ∈ s, 0 < a i := by
        by_contra h
        push Not at h
        have hle : ∑ i ∈ s, a i ≤ 0 := Finset.sum_nonpos h
        linarith
      exact lt_of_lt_of_le (hab i (Finset.mem_insert_of_mem hi) hai)
        (Finset.single_le_sum (fun j hj => hb j (Finset.mem_insert_of_mem hj)) hi)
    have htwo := logb_sum_ineq_two ha_x ha_s hb_x hb_s h1 h2
    have hih := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      (fun i hi => hab i (Finset.mem_insert_of_mem hi))
    linarith

private lemma measureReal_iUnion_fintype {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : ι → Set Ω)
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j))) :
    μ.real (⋃ i, s i) = ∑ i : ι, μ.real (s i) := by
  have h1 : μ (⋃ i, s i) = ∑ i : ι, μ (s i) := by
    rw [measure_iUnion hd hm, tsum_fintype]
  simp only [Measure.real, h1, ENNReal.toReal_sum (fun i _ => measure_ne_top μ (s i))]

private lemma measureReal_biUnion_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (t : Finset ι) (s : ι → Set Ω)
    (hm : ∀ i ∈ t, MeasurableSet (s i))
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (s i) (s j)) :
    μ.real (⋃ i ∈ t, s i) = ∑ i ∈ t, μ.real (s i) := by
  have h1 : μ (⋃ i ∈ t, s i) = ∑ i ∈ t, μ (s i) :=
    measure_biUnion_finset (fun i hi j hj hij => hd i hi j hj hij) hm
  simp only [Measure.real, h1, ENNReal.toReal_sum (fun i _ => measure_ne_top μ (s i))]

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (h : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma mutualInfoFin_nonneg {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xrv : Ω → X) (Yrv : Ω → Y)
    (hX : ∀ x, MeasurableSet {ω | Xrv ω = x})
    (hY : ∀ y, MeasurableSet {ω | Yrv ω = y}) :
    0 ≤ mutualInfoFin μ Xrv Yrv := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsumX : ∑ x : X, μ.real {ω | Xrv ω = x} = 1 := by
    rw [← measureReal_iUnion_fintype μ (fun x => {ω | Xrv ω = x}) hX]
    · have : (⋃ x : X, {ω | Xrv ω = x}) = Set.univ := by ext ω; simp
      rw [this, probReal_univ]
    · intro x₁ x₂ hne
      rw [Set.disjoint_left]
      intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hsumY : ∑ y : Y, μ.real {ω | Yrv ω = y} = 1 := by
    rw [← measureReal_iUnion_fintype μ (fun y => {ω | Yrv ω = y}) hY]
    · have : (⋃ y : Y, {ω | Yrv ω = y}) = Set.univ := by ext ω; simp
      rw [this, probReal_univ]
    · intro y₁ y₂ hne
      rw [Set.disjoint_left]
      intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hsumXY : ∑ x : X, ∑ y : Y, μ.real {ω | Xrv ω = x ∧ Yrv ω = y} = 1 := by
    rw [← Fintype.sum_prod_type']
    rw [← measureReal_iUnion_fintype μ (fun p : X × Y => {ω | Xrv ω = p.1 ∧ Yrv ω = p.2})]
    · have : (⋃ p : X × Y, {ω | Xrv ω = p.1 ∧ Yrv ω = p.2}) = Set.univ := by
        ext ω; simp
      rw [this, probReal_univ]
    · intro p; exact (hX p.1).inter (hY p.2)
    · intro p₁ p₂ hne
      rw [Set.disjoint_left]
      intro ω ⟨h1, h2⟩ ⟨h3, h4⟩
      exact hne (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  have hineq := logb_sum_ineq_finset (Finset.univ : Finset (X × Y))
    (fun p => μ.real {ω | Xrv ω = p.1 ∧ Yrv ω = p.2})
    (fun p => μ.real {ω | Xrv ω = p.1} * μ.real {ω | Yrv ω = p.2})
    (fun _ _ => measureReal_nonneg)
    (fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
    (fun p _ hp => by
      have hx : 0 < μ.real {ω | Xrv ω = p.1} := lt_of_lt_of_le hp
        (measureReal_mono (fun _ h => h.1))
      have hy : 0 < μ.real {ω | Yrv ω = p.2} := lt_of_lt_of_le hp
        (measureReal_mono (fun _ h => h.2))
      exact mul_pos hx hy)
  have hprod : ∑ p : X × Y, μ.real {ω | Xrv ω = p.1} * μ.real {ω | Yrv ω = p.2} = 1 := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, hsumX, hsumY, one_mul]
  have hsumXY' : ∑ p : X × Y, μ.real {ω | Xrv ω = p.1 ∧ Yrv ω = p.2} = 1 := by
    rw [Fintype.sum_prod_type]; exact hsumXY
  rw [hsumXY', hprod, div_one, Real.logb_one, mul_zero] at hineq
  rw [Fintype.sum_prod_type] at hineq
  exact hineq

private lemma mutualInfo_eq_mutualInfoFin {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xrv : Ω → X) (Yrv : Ω → Y)
    (hX : Measurable Xrv) (hY : Measurable Yrv) :
    mutualInfo μ Xrv Yrv = ENNReal.ofReal (mutualInfoFin μ Xrv Yrv) := by
  apply le_antisymm
  · refine iSup₂_le fun A B => ENNReal.ofReal_le_ofReal ?_
    -- Show mutualInfoPart μ Xrv Yrv A B ≤ mutualInfoFin μ Xrv Yrv via log-sum inequality
    unfold mutualInfoPart mutualInfoFin
    have hXset : ∀ x : X, MeasurableSet {ω | Xrv ω = x} := fun x => hX (MeasurableSet.singleton x)
    have hYset : ∀ y : Y, MeasurableSet {ω | Yrv ω = y} := fun y => hY (MeasurableSet.singleton y)
    have hA_eq : ∀ i : Fin A.card,
        μ.real (Xrv ⁻¹' A.parts i) = ∑ x ∈ Finset.univ.filter (fun x => x ∈ A.parts i),
          μ.real {ω | Xrv ω = x} := by
      intro i
      rw [← measureReal_biUnion_finset μ (Finset.univ.filter (fun x => x ∈ A.parts i))
          (fun x => {ω | Xrv ω = x})]
      · congr 1; ext ω; simp
      · intro x _; exact hXset x
      · intro x₁ _ x₂ _ hne
        rw [Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
    have hB_eq : ∀ j : Fin B.card,
        μ.real (Yrv ⁻¹' B.parts j) = ∑ y ∈ Finset.univ.filter (fun y => y ∈ B.parts j),
          μ.real {ω | Yrv ω = y} := by
      intro j
      rw [← measureReal_biUnion_finset μ (Finset.univ.filter (fun y => y ∈ B.parts j))
          (fun y => {ω | Yrv ω = y})]
      · congr 1; ext ω; simp
      · intro y _; exact hYset y
      · intro y₁ _ y₂ _ hne
        rw [Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
    have hAB_eq : ∀ (i : Fin A.card) (j : Fin B.card),
        μ.real (Xrv ⁻¹' A.parts i ∩ Yrv ⁻¹' B.parts j) =
          ∑ p ∈ (Finset.univ.filter (fun x => x ∈ A.parts i)) ×ˢ
                (Finset.univ.filter (fun y => y ∈ B.parts j)),
            μ.real {ω | Xrv ω = p.1 ∧ Yrv ω = p.2} := by
      intro i j
      rw [← measureReal_biUnion_finset μ
          ((Finset.univ.filter (fun x => x ∈ A.parts i)) ×ˢ
           (Finset.univ.filter (fun y => y ∈ B.parts j)))
          (fun p => {ω | Xrv ω = p.1 ∧ Yrv ω = p.2})]
      · congr 1; ext ω; simp
      · intro p _; exact (hXset p.1).inter (hYset p.2)
      · intro p₁ _ p₂ _ hne
        rw [Set.disjoint_left]; intro ω ⟨h1, h2⟩ ⟨h3, h4⟩
        exact hne (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
    have hstep : ∀ (i : Fin A.card) (j : Fin B.card),
        let pxy := μ.real (Xrv ⁻¹' A.parts i ∩ Yrv ⁻¹' B.parts j)
        let px := μ.real (Xrv ⁻¹' A.parts i)
        let py := μ.real (Yrv ⁻¹' B.parts j)
        pxy * Real.logb 2 (pxy / (px * py)) ≤
          ∑ p ∈ (Finset.univ.filter (fun x => x ∈ A.parts i)) ×ˢ
                (Finset.univ.filter (fun y => y ∈ B.parts j)),
            let qxy := μ.real {ω | Xrv ω = p.1 ∧ Yrv ω = p.2}
            let qx := μ.real {ω | Xrv ω = p.1}
            let qy := μ.real {ω | Yrv ω = p.2}
            qxy * Real.logb 2 (qxy / (qx * qy)) := by
      intro i j
      dsimp only
      rw [hAB_eq i j, hA_eq i, hB_eq j, Finset.sum_mul_sum]
      set sA := Finset.univ.filter (fun x => x ∈ A.parts i)
      set sB := Finset.univ.filter (fun y => y ∈ B.parts j)
      have hprod_eq : ∑ x ∈ sA, ∑ y ∈ sB,
              μ.real {ω | Xrv ω = x} * μ.real {ω | Yrv ω = y} =
          ∑ p ∈ sA ×ˢ sB,
            μ.real {ω | Xrv ω = p.1} * μ.real {ω | Yrv ω = p.2} :=
        (Finset.sum_product sA sB (fun p : X × Y => μ.real {ω | Xrv ω = p.1} * μ.real {ω | Yrv ω = p.2})).symm
      rw [hprod_eq]
      exact logb_sum_ineq_finset (sA ×ˢ sB)
        (fun p => μ.real {ω | Xrv ω = p.1 ∧ Yrv ω = p.2})
        (fun p => μ.real {ω | Xrv ω = p.1} * μ.real {ω | Yrv ω = p.2})
        (fun _ _ => measureReal_nonneg)
        (fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
        (fun p _ hp => mul_pos (lt_of_lt_of_le hp (measureReal_mono (fun _ h => h.1)))
                               (lt_of_lt_of_le hp (measureReal_mono (fun _ h => h.2))))
    calc ∑ i : Fin A.card, ∑ j : Fin B.card,
          let pxy := μ.real (Xrv ⁻¹' A.parts i ∩ Yrv ⁻¹' B.parts j)
          let px := μ.real (Xrv ⁻¹' A.parts i)
          let py := μ.real (Yrv ⁻¹' B.parts j)
          pxy * Real.logb 2 (pxy / (px * py))
      _ ≤ ∑ i : Fin A.card, ∑ j : Fin B.card,
          ∑ p ∈ (Finset.univ.filter (fun x => x ∈ A.parts i)) ×ˢ
                (Finset.univ.filter (fun y => y ∈ B.parts j)),
            let qxy := μ.real {ω | Xrv ω = p.1 ∧ Yrv ω = p.2}
            let qx := μ.real {ω | Xrv ω = p.1}
            let qy := μ.real {ω | Yrv ω = p.2}
            qxy * Real.logb 2 (qxy / (qx * qy)) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hstep i j))
      _ = ∑ i : Fin A.card, ∑ x ∈ Finset.univ.filter (fun x => x ∈ A.parts i),
          ∑ j : Fin B.card, ∑ y ∈ Finset.univ.filter (fun y => y ∈ B.parts j),
            let qxy := μ.real {ω | Xrv ω = x ∧ Yrv ω = y}
            let qx := μ.real {ω | Xrv ω = x}
            let qy := μ.real {ω | Yrv ω = y}
            qxy * Real.logb 2 (qxy / (qx * qy)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          trans (∑ j : Fin B.card, ∑ x ∈ Finset.univ.filter (fun x => x ∈ A.parts i),
            ∑ y ∈ Finset.univ.filter (fun y => y ∈ B.parts j),
              let qxy := μ.real {ω | Xrv ω = x ∧ Yrv ω = y}
              let qx := μ.real {ω | Xrv ω = x}
              let qy := μ.real {ω | Yrv ω = y}
              qxy * Real.logb 2 (qxy / (qx * qy)))
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_product]
          · rw [Finset.sum_comm]
      _ = ∑ x : X, ∑ y : Y,
            let qxy := μ.real {ω | Xrv ω = x ∧ Yrv ω = y}
            let qx := μ.real {ω | Xrv ω = x}
            let qy := μ.real {ω | Yrv ω = y}
            qxy * Real.logb 2 (qxy / (qx * qy)) := by
          have hpartX : ∀ f : X → ℝ,
              ∑ i : Fin A.card, ∑ x ∈ Finset.univ.filter (fun x => x ∈ A.parts i), f x = ∑ x : X, f x := by
            intro f
            rw [← Finset.sum_biUnion]
            · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
              have hx : x ∈ (⋃ i, A.parts i) := by rw [A.cover]; trivial
              exact Set.mem_iUnion.mp hx
            · intro i _ j _ hij
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro x hxi hxj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
              exact Set.disjoint_left.mp (A.pairwise_disjoint hij) hxi hxj
          have hpartY : ∀ f : Y → ℝ,
              ∑ j : Fin B.card, ∑ y ∈ Finset.univ.filter (fun y => y ∈ B.parts j), f y = ∑ y : Y, f y := by
            intro f
            rw [← Finset.sum_biUnion]
            · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
              have hy : y ∈ (⋃ j, B.parts j) := by rw [B.cover]; trivial
              exact Set.mem_iUnion.mp hy
            · intro i _ j _ hij
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro y hyi hyj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyi hyj
              exact Set.disjoint_left.mp (B.pairwise_disjoint hij) hyi hyj
          rw [hpartX]
          exact Finset.sum_congr rfl fun x _ => hpartY _
  · -- Lower bound: singleton partitions
    let eX := Fintype.equivFin X
    let eY := Fintype.equivFin Y
    let AX : FinMeasPartition X :=
      { card := Fintype.card X
        parts := fun i => {eX.symm i}
        measurable := fun _ => MeasurableSet.of_discrete
        pairwise_disjoint := fun i j hij => Set.disjoint_singleton.mpr (fun h => hij (eX.symm.injective h))
        cover := by ext x; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]; exact ⟨eX x, by simp⟩ }
    let BY : FinMeasPartition Y :=
      { card := Fintype.card Y
        parts := fun j => {eY.symm j}
        measurable := fun _ => MeasurableSet.of_discrete
        pairwise_disjoint := fun i j hij => Set.disjoint_singleton.mpr (fun h => hij (eY.symm.injective h))
        cover := by ext y; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]; exact ⟨eY y, by simp⟩ }
    refine le_iSup₂_of_le AX BY ?_
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    unfold mutualInfoFin mutualInfoPart
    rw [← Equiv.sum_comp eX.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp eY.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl

-- ============================================================================
-- Claim 1: Lemma 2.5 (Data-Processing inequality)
-- ============================================================================

def claim_1 : Prop :=
  ∀ {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xrv : Ω → X) (Yrv : Ω → Y) (f : Y → Z),
    Measurable Xrv → Measurable Yrv → Measurable f →
    mutualInfo μ Xrv (f ∘ Yrv) ≤ mutualInfo μ Xrv Yrv

theorem prove_claim_1 : claim_1 := by
  intro Ω X Y Z _ _ _ _ μ _ Xrv Yrv f _ _ hf
  refine iSup₂_le fun A C => ?_
  let B : FinMeasPartition Y :=
    { card := C.card
      parts := fun j => f ⁻¹' C.parts j
      measurable := fun j => hf (C.measurable j)
      pairwise_disjoint := fun i j hij => (C.pairwise_disjoint hij).preimage f
      cover := by rw [← Set.preimage_iUnion, C.cover, Set.preimage_univ] }
  refine le_iSup₂_of_le A B ?_
  apply le_of_eq
  congr 1

-- ============================================================================
-- Claim 2: Lemma 2.6 (Law convergence implies convergence of mutual information)
-- ============================================================================

private lemma mutualInfoFin_eq_entropy {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xrv : Ω → X) (Yrv : Ω → Y)
    (hX : ∀ x, MeasurableSet {ω | Xrv ω = x})
    (hY : ∀ y, MeasurableSet {ω | Yrv ω = y}) :
    mutualInfoFin μ Xrv Yrv =
      (∑ x : X, ∑ y : Y, μ.real {ω | Xrv ω = x ∧ Yrv ω = y} *
          Real.log (μ.real {ω | Xrv ω = x ∧ Yrv ω = y})
        - ∑ x : X, μ.real {ω | Xrv ω = x} * Real.log (μ.real {ω | Xrv ω = x})
        - ∑ y : Y, μ.real {ω | Yrv ω = y} * Real.log (μ.real {ω | Yrv ω = y})) / Real.log 2 := by
  unfold mutualInfoFin
  simp only [Real.logb, ← mul_div_assoc]
  have : ∀ x : X, ∑ y : Y, μ.real {ω | Xrv ω = x ∧ Yrv ω = y} *
      Real.log (μ.real {ω | Xrv ω = x ∧ Yrv ω = y} / (μ.real {ω | Xrv ω = x} * μ.real {ω | Yrv ω = y})) / Real.log 2
      = (∑ y : Y, μ.real {ω | Xrv ω = x ∧ Yrv ω = y} *
      Real.log (μ.real {ω | Xrv ω = x ∧ Yrv ω = y} / (μ.real {ω | Xrv ω = x} * μ.real {ω | Yrv ω = y}))) / Real.log 2 :=
    fun x => (Finset.sum_div _ _ _).symm
  simp_rw [this, ← Finset.sum_div]
  congr 1
  have hmargX : ∀ x : X, ∑ y : Y, μ.real {ω | Xrv ω = x ∧ Yrv ω = y} = μ.real {ω | Xrv ω = x} := by
    intro x
    rw [← measureReal_iUnion_fintype μ (fun y => {ω | Xrv ω = x ∧ Yrv ω = y})]
    · congr 1; ext ω; simp
    · intro y; exact (hX x).inter (hY y)
    · intro y₁ y₂ hne
      rw [Set.disjoint_left]; intro ω ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
  have hmargY : ∀ y : Y, ∑ x : X, μ.real {ω | Xrv ω = x ∧ Yrv ω = y} = μ.real {ω | Yrv ω = y} := by
    intro y
    rw [← measureReal_iUnion_fintype μ (fun x => {ω | Xrv ω = x ∧ Yrv ω = y})]
    · congr 1; ext ω; simp
    · intro x; exact (hX x).inter (hY y)
    · intro x₁ x₂ hne
      rw [Set.disjoint_left]; intro ω ⟨h1, _⟩ ⟨h2, _⟩; exact hne (h1.symm.trans h2)
  have hterm : ∀ (x : X) (y : Y),
      μ.real {ω | Xrv ω = x ∧ Yrv ω = y} *
        Real.log (μ.real {ω | Xrv ω = x ∧ Yrv ω = y} / (μ.real {ω | Xrv ω = x} * μ.real {ω | Yrv ω = y})) =
      μ.real {ω | Xrv ω = x ∧ Yrv ω = y} * Real.log (μ.real {ω | Xrv ω = x ∧ Yrv ω = y})
        - μ.real {ω | Xrv ω = x ∧ Yrv ω = y} * Real.log (μ.real {ω | Xrv ω = x})
        - μ.real {ω | Xrv ω = x ∧ Yrv ω = y} * Real.log (μ.real {ω | Yrv ω = y}) := by
    intro x y
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := {ω | Xrv ω = x ∧ Yrv ω = y})) with h0 | hpos
    · rw [← h0]; ring
    · have hx : 0 < μ.real {ω | Xrv ω = x} := lt_of_lt_of_le hpos (measureReal_mono (fun _ h => h.1))
      have hy : 0 < μ.real {ω | Yrv ω = y} := lt_of_lt_of_le hpos (measureReal_mono (fun _ h => h.2))
      rw [Real.log_div hpos.ne' (mul_pos hx hy).ne', Real.log_mul hx.ne' hy.ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsumX : ∑ x : X, ∑ y : Y, μ.real {ω | Xrv ω = x ∧ Yrv ω = y} * Real.log (μ.real {ω | Xrv ω = x}) =
      ∑ x : X, μ.real {ω | Xrv ω = x} * Real.log (μ.real {ω | Xrv ω = x}) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, hmargX x]
  have hsumY : ∑ x : X, ∑ y : Y, μ.real {ω | Xrv ω = x ∧ Yrv ω = y} * Real.log (μ.real {ω | Yrv ω = y}) =
      ∑ y : Y, μ.real {ω | Yrv ω = y} * Real.log (μ.real {ω | Yrv ω = y}) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, hmargY y]
  rw [hsumX, hsumY]

def claim_2 : Prop :=
  ∀ {Ω X Y : Type} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xrv : ℕ → Ω → X) (Yrv : ℕ → Ω → Y) (X₀ : Ω → X) (Y₀ : Ω → Y),
    (∀ n, Measurable (Xrv n)) → (∀ n, Measurable (Yrv n)) →
    Measurable X₀ → Measurable Y₀ →
    (∀ x y, Tendsto (fun n => μ.real {ω | Xrv n ω = x ∧ Yrv n ω = y})
      atTop (nhds (μ.real {ω | X₀ ω = x ∧ Y₀ ω = y}))) →
    Tendsto (fun n => mutualInfo μ (Xrv n) (Yrv n)) atTop (nhds (mutualInfo μ X₀ Y₀))

theorem prove_claim_2 : claim_2 := by
  intro Ω X Y _ _ _ _ _ _ _ μ _ Xrv Yrv X₀ Y₀ hXn hYn hX₀ hY₀ hconv
  have hXn_set : ∀ n x, MeasurableSet {ω | Xrv n ω = x} :=
    fun n x => hXn n (MeasurableSet.singleton x)
  have hYn_set : ∀ n y, MeasurableSet {ω | Yrv n ω = y} :=
    fun n y => hYn n (MeasurableSet.singleton y)
  have hX₀_set : ∀ x, MeasurableSet {ω | X₀ ω = x} :=
    fun x => hX₀ (MeasurableSet.singleton x)
  have hY₀_set : ∀ y, MeasurableSet {ω | Y₀ ω = y} :=
    fun y => hY₀ (MeasurableSet.singleton y)
  have heq : (fun n => mutualInfo μ (Xrv n) (Yrv n)) =
      fun n => ENNReal.ofReal (mutualInfoFin μ (Xrv n) (Yrv n)) := by
    ext n; exact mutualInfo_eq_mutualInfoFin μ (Xrv n) (Yrv n) (hXn n) (hYn n)
  rw [heq, mutualInfo_eq_mutualInfoFin μ X₀ Y₀ hX₀ hY₀]
  refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
  have heq' : (fun n => mutualInfoFin μ (Xrv n) (Yrv n)) = fun n =>
      (∑ x : X, ∑ y : Y, μ.real {ω | Xrv n ω = x ∧ Yrv n ω = y} *
          Real.log (μ.real {ω | Xrv n ω = x ∧ Yrv n ω = y})
        - ∑ x : X, μ.real {ω | Xrv n ω = x} * Real.log (μ.real {ω | Xrv n ω = x})
        - ∑ y : Y, μ.real {ω | Yrv n ω = y} * Real.log (μ.real {ω | Yrv n ω = y})) / Real.log 2 := by
    ext n; exact mutualInfoFin_eq_entropy μ (Xrv n) (Yrv n) (hXn_set n) (hYn_set n)
  rw [heq', mutualInfoFin_eq_entropy μ X₀ Y₀ hX₀_set hY₀_set]
  have hconvX : ∀ x : X, Tendsto (fun n => μ.real {ω | Xrv n ω = x})
      atTop (nhds (μ.real {ω | X₀ ω = x})) := by
    intro x
    have h1 : ∀ n, μ.real {ω | Xrv n ω = x} = ∑ y : Y, μ.real {ω | Xrv n ω = x ∧ Yrv n ω = y} := by
      intro n
      rw [← measureReal_iUnion_fintype μ (fun y => {ω | Xrv n ω = x ∧ Yrv n ω = y})]
      · congr 1; ext ω; simp
      · intro y; exact (hXn_set n x).inter (hYn_set n y)
      · intro y₁ y₂ hne; rw [Set.disjoint_left]; intro ω ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
    have h2 : μ.real {ω | X₀ ω = x} = ∑ y : Y, μ.real {ω | X₀ ω = x ∧ Y₀ ω = y} := by
      rw [← measureReal_iUnion_fintype μ (fun y => {ω | X₀ ω = x ∧ Y₀ ω = y})]
      · congr 1; ext ω; simp
      · intro y; exact (hX₀_set x).inter (hY₀_set y)
      · intro y₁ y₂ hne; rw [Set.disjoint_left]; intro ω ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
    simp_rw [h1]; rw [h2]
    exact tendsto_sum_finset _ _ _ fun y _ => hconv x y
  have hconvY : ∀ y : Y, Tendsto (fun n => μ.real {ω | Yrv n ω = y})
      atTop (nhds (μ.real {ω | Y₀ ω = y})) := by
    intro y
    have h1 : ∀ n, μ.real {ω | Yrv n ω = y} = ∑ x : X, μ.real {ω | Xrv n ω = x ∧ Yrv n ω = y} := by
      intro n
      rw [← measureReal_iUnion_fintype μ (fun x => {ω | Xrv n ω = x ∧ Yrv n ω = y})]
      · congr 1; ext ω; simp
      · intro x; exact (hXn_set n x).inter (hYn_set n y)
      · intro x₁ x₂ hne; rw [Set.disjoint_left]; intro ω ⟨h1, _⟩ ⟨h2, _⟩; exact hne (h1.symm.trans h2)
    have h2 : μ.real {ω | Y₀ ω = y} = ∑ x : X, μ.real {ω | X₀ ω = x ∧ Y₀ ω = y} := by
      rw [← measureReal_iUnion_fintype μ (fun x => {ω | X₀ ω = x ∧ Y₀ ω = y})]
      · congr 1; ext ω; simp
      · intro x; exact (hX₀_set x).inter (hY₀_set y)
      · intro x₁ x₂ hne; rw [Set.disjoint_left]; intro ω ⟨h1, _⟩ ⟨h2, _⟩; exact hne (h1.symm.trans h2)
    simp_rw [h1]; rw [h2]
    exact tendsto_sum_finset _ _ _ fun x _ => hconv x y
  have hml := Real.continuous_mul_log
  refine Filter.Tendsto.div_const ?_ (Real.log 2)
  refine Filter.Tendsto.sub (Filter.Tendsto.sub ?_ ?_) ?_
  · exact tendsto_sum_finset _ _ _ fun x _ => tendsto_sum_finset _ _ _ fun y _ =>
      (hml.tendsto _).comp (hconv x y)
  · exact tendsto_sum_finset _ _ _ fun x _ => (hml.tendsto _).comp (hconvX x)
  · exact tendsto_sum_finset _ _ _ fun y _ => (hml.tendsto _).comp (hconvY y)

-- ============================================================================
-- Claim 3: Lemma 2.7 (Subadditivity of mutual information)
-- ============================================================================

def claim_3 : Prop :=
  ∀ {Ω X Y Z : Type} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xrv : Ω → X) (Yrv : Ω → Y) (Zrv : Ω → Z),
    Measurable Xrv → Measurable Yrv → Measurable Zrv →
    (∀ x y z, μ.real {ω | Zrv ω = z} ≠ 0 →
      μ.real {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z} / μ.real {ω | Zrv ω = z} =
        (μ.real {ω | Xrv ω = x ∧ Zrv ω = z} / μ.real {ω | Zrv ω = z}) *
        (μ.real {ω | Yrv ω = y ∧ Zrv ω = z} / μ.real {ω | Zrv ω = z})) →
    mutualInfo μ (fun ω => (Xrv ω, Yrv ω)) Zrv ≤ mutualInfo μ Xrv Zrv + mutualInfo μ Yrv Zrv

theorem prove_claim_3 : claim_3 := by
  intro Ω X Y Z _ _ _ _ _ _ _ _ _ _ μ _ Xrv Yrv Zrv hX hY hZ hci
  have hXset : ∀ x, MeasurableSet {ω | Xrv ω = x} := fun x => hX (MeasurableSet.singleton x)
  have hYset : ∀ y, MeasurableSet {ω | Yrv ω = y} := fun y => hY (MeasurableSet.singleton y)
  have hZset : ∀ z, MeasurableSet {ω | Zrv ω = z} := fun z => hZ (MeasurableSet.singleton z)
  have hXYset : ∀ p : X × Y, MeasurableSet {ω | (Xrv ω, Yrv ω) = p} := fun p => by
    have : {ω | (Xrv ω, Yrv ω) = p} = {ω | Xrv ω = p.1} ∩ {ω | Yrv ω = p.2} := by
      ext ω; simp [Prod.ext_iff]
    rw [this]; exact (hXset p.1).inter (hYset p.2)
  have hXY_meas : Measurable (fun ω => (Xrv ω, Yrv ω)) := hX.prodMk hY
  rw [mutualInfo_eq_mutualInfoFin μ _ Zrv hXY_meas hZ,
      mutualInfo_eq_mutualInfoFin μ Xrv Zrv hX hZ,
      mutualInfo_eq_mutualInfoFin μ Yrv Zrv hY hZ]
  rw [← ENNReal.ofReal_add (mutualInfoFin_nonneg μ Xrv Zrv hXset hZset)
                            (mutualInfoFin_nonneg μ Yrv Zrv hYset hZset)]
  apply ENNReal.ofReal_le_ofReal
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mutualInfoFin_eq_entropy μ _ Zrv hXYset hZset,
      mutualInfoFin_eq_entropy μ Xrv Zrv hXset hZset,
      mutualInfoFin_eq_entropy μ Yrv Zrv hYset hZset,
      ← add_div]
  apply div_le_div_of_nonneg_right _ hlog2.le
  -- Conditional independence identity:
  -- ∑_{x,y,z} p(x,y,z) log p(x,y,z) - ∑_z p(z) log p(z)
  -- = ∑_{x,z} p(x,z) log p(x,z) + ∑_{y,z} p(y,z) log p(y,z) - 2 ∑_z p(z) log p(z)
  have hci_mul : ∀ x y z,
      μ.real {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z} * μ.real {ω | Zrv ω = z} =
      μ.real {ω | Xrv ω = x ∧ Zrv ω = z} * μ.real {ω | Yrv ω = y ∧ Zrv ω = z} := by
    intro x y z
    by_cases hz : μ.real {ω | Zrv ω = z} = 0
    · have hxz : μ.real {ω | Xrv ω = x ∧ Zrv ω = z} = 0 := by
        apply le_antisymm _ measureReal_nonneg
        rw [← hz]; exact measureReal_mono (fun _ h => h.2)
      rw [hz, hxz, mul_zero, zero_mul]
    · have h := hci x y z hz
      have h1 : μ.real {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z} / μ.real {ω | Zrv ω = z} *
          (μ.real {ω | Zrv ω = z} * μ.real {ω | Zrv ω = z}) =
          (μ.real {ω | Xrv ω = x ∧ Zrv ω = z} / μ.real {ω | Zrv ω = z}) *
          (μ.real {ω | Yrv ω = y ∧ Zrv ω = z} / μ.real {ω | Zrv ω = z}) *
          (μ.real {ω | Zrv ω = z} * μ.real {ω | Zrv ω = z}) := by rw [h]
      field_simp [hz] at h1
      linarith
  have hmarg_xz : ∀ x z, ∑ y : Y, μ.real {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z} =
      μ.real {ω | Xrv ω = x ∧ Zrv ω = z} := by
    intro x z
    rw [← measureReal_iUnion_fintype μ (fun y => {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z})]
    · congr 1; ext ω; simp
    · intro y; exact (hXset x).inter ((hYset y).inter (hZset z))
    · intro y₁ y₂ hne; rw [Set.disjoint_left]; intro ω ⟨_, h1, _⟩ ⟨_, h2, _⟩; exact hne (h1.symm.trans h2)
  have hmarg_yz : ∀ y z, ∑ x : X, μ.real {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z} =
      μ.real {ω | Yrv ω = y ∧ Zrv ω = z} := by
    intro y z
    rw [← measureReal_iUnion_fintype μ (fun x => {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z})]
    · congr 1; ext ω; simp
    · intro x; exact (hXset x).inter ((hYset y).inter (hZset z))
    · intro x₁ x₂ hne; rw [Set.disjoint_left]; intro ω ⟨h1, _, _⟩ ⟨h2, _, _⟩; exact hne (h1.symm.trans h2)
  have hmarg_z : ∀ z, ∑ x : X, μ.real {ω | Xrv ω = x ∧ Zrv ω = z} = μ.real {ω | Zrv ω = z} := by
    intro z
    rw [← measureReal_iUnion_fintype μ (fun x => {ω | Xrv ω = x ∧ Zrv ω = z})]
    · congr 1; ext ω; simp
    · intro x; exact (hXset x).inter (hZset z)
    · intro x₁ x₂ hne; rw [Set.disjoint_left]; intro ω ⟨h1, _⟩ ⟨h2, _⟩; exact hne (h1.symm.trans h2)
  have hcond_eq :
      ∑ p : X × Y, ∑ z : Z, μ.real {ω | (Xrv ω, Yrv ω) = p ∧ Zrv ω = z} *
        Real.log (μ.real {ω | (Xrv ω, Yrv ω) = p ∧ Zrv ω = z})
      = ∑ x : X, ∑ z : Z, μ.real {ω | Xrv ω = x ∧ Zrv ω = z} *
          Real.log (μ.real {ω | Xrv ω = x ∧ Zrv ω = z})
        + ∑ y : Y, ∑ z : Z, μ.real {ω | Yrv ω = y ∧ Zrv ω = z} *
          Real.log (μ.real {ω | Yrv ω = y ∧ Zrv ω = z})
        - ∑ z : Z, μ.real {ω | Zrv ω = z} * Real.log (μ.real {ω | Zrv ω = z}) := by
    rw [Fintype.sum_prod_type]
    have hpt : ∀ (x : X) (y : Y) (z : Z),
        μ.real {ω | (Xrv ω, Yrv ω) = (x, y) ∧ Zrv ω = z} *
          Real.log (μ.real {ω | (Xrv ω, Yrv ω) = (x, y) ∧ Zrv ω = z}) =
        μ.real {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z} *
          Real.log (μ.real {ω | Xrv ω = x ∧ Zrv ω = z}) +
        μ.real {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z} *
          Real.log (μ.real {ω | Yrv ω = y ∧ Zrv ω = z}) -
        μ.real {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z} *
          Real.log (μ.real {ω | Zrv ω = z}) := by
      intro x y z
      have hset : {ω | (Xrv ω, Yrv ω) = (x, y) ∧ Zrv ω = z} =
          {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z} := by
        ext ω; simp [Prod.ext_iff, and_assoc]
      rw [hset]
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ)
          (s := {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z})) with h0 | hpos
      · rw [← h0]; ring
      · have hz : 0 < μ.real {ω | Zrv ω = z} := lt_of_lt_of_le hpos (measureReal_mono (fun _ h => h.2.2))
        have hxz : 0 < μ.real {ω | Xrv ω = x ∧ Zrv ω = z} :=
          lt_of_lt_of_le hpos (measureReal_mono (fun _ h => ⟨h.1, h.2.2⟩))
        have hyz : 0 < μ.real {ω | Yrv ω = y ∧ Zrv ω = z} :=
          lt_of_lt_of_le hpos (measureReal_mono (fun _ h => ⟨h.2.1, h.2.2⟩))
        have heq : μ.real {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z} =
            (μ.real {ω | Xrv ω = x ∧ Zrv ω = z} * μ.real {ω | Yrv ω = y ∧ Zrv ω = z}) /
              μ.real {ω | Zrv ω = z} := by
          rw [eq_div_iff hz.ne']; exact hci_mul x y z
        conv_lhs => rw [heq]
        rw [Real.log_div (mul_pos hxz hyz).ne' hz.ne', Real.log_mul hxz.ne' hyz.ne', ← heq]
        ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 : ∑ x : X, ∑ y : Y, ∑ z : Z,
        μ.real {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z} *
          Real.log (μ.real {ω | Xrv ω = x ∧ Zrv ω = z}) =
        ∑ x : X, ∑ z : Z, μ.real {ω | Xrv ω = x ∧ Zrv ω = z} *
          Real.log (μ.real {ω | Xrv ω = x ∧ Zrv ω = z}) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_mul, hmarg_xz x z]
    have s2 : ∑ x : X, ∑ y : Y, ∑ z : Z,
        μ.real {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z} *
          Real.log (μ.real {ω | Yrv ω = y ∧ Zrv ω = z}) =
        ∑ y : Y, ∑ z : Z, μ.real {ω | Yrv ω = y ∧ Zrv ω = z} *
          Real.log (μ.real {ω | Yrv ω = y ∧ Zrv ω = z}) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_mul, hmarg_yz y z]
    have s3 : ∑ x : X, ∑ y : Y, ∑ z : Z,
        μ.real {ω | Xrv ω = x ∧ Yrv ω = y ∧ Zrv ω = z} *
          Real.log (μ.real {ω | Zrv ω = z}) =
        ∑ z : Z, μ.real {ω | Zrv ω = z} * Real.log (μ.real {ω | Zrv ω = z}) := by
      trans (∑ x : X, ∑ z : Z, μ.real {ω | Xrv ω = x ∧ Zrv ω = z} * Real.log (μ.real {ω | Zrv ω = z}))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_mul, hmarg_xz x z]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_mul, hmarg_z z]
    rw [s1, s2, s3]
  -- Also I(X; Y) ≥ 0 gives ∑ p(x,y) log p(x,y) ≥ ∑ p(x) log p(x) + ∑ p(y) log p(y)
  have hIXY := mutualInfoFin_nonneg μ Xrv Yrv hXset hYset
  rw [mutualInfoFin_eq_entropy μ Xrv Yrv hXset hYset] at hIXY
  have hsub : 0 ≤ ∑ x : X, ∑ y : Y, μ.real {ω | Xrv ω = x ∧ Yrv ω = y} *
        Real.log (μ.real {ω | Xrv ω = x ∧ Yrv ω = y})
      - ∑ x : X, μ.real {ω | Xrv ω = x} * Real.log (μ.real {ω | Xrv ω = x})
      - ∑ y : Y, μ.real {ω | Yrv ω = y} * Real.log (μ.real {ω | Yrv ω = y}) :=
    (div_nonneg_iff.mp hIXY).elim (fun h => h.1) (fun h => absurd h.2 (not_le_of_gt hlog2))
  have hpair_eq : ∑ p : X × Y, μ.real {ω | (Xrv ω, Yrv ω) = p} *
      Real.log (μ.real {ω | (Xrv ω, Yrv ω) = p}) =
      ∑ x : X, ∑ y : Y, μ.real {ω | Xrv ω = x ∧ Yrv ω = y} *
        Real.log (μ.real {ω | Xrv ω = x ∧ Yrv ω = y}) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have : {ω | (Xrv ω, Yrv ω) = (x, y)} = {ω | Xrv ω = x ∧ Yrv ω = y} := by
      ext ω; simp [Prod.ext_iff]
    rw [this]
  rw [hcond_eq, hpair_eq]
  linarith

-- ============================================================================
-- Claim 4: Lemma 2.8 (Concavity/convexity of mutual information)
-- ============================================================================

def claim_4 : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (t : ℝ), 0 ≤ t → t ≤ 1 →
    (∀ (μ₁ μ₂ : X → ℝ) (ν : X → Y → ℝ),
      (∀ x, 0 ≤ μ₁ x) → (∑ x, μ₁ x = 1) →
      (∀ x, 0 ≤ μ₂ x) → (∑ x, μ₂ x = 1) →
      (∀ x, (∀ y, 0 ≤ ν x y) ∧ ∑ y, ν x y = 1) →
      mutualInfoPMF (fun x => (1 - t) * μ₁ x + t * μ₂ x) ν ≥
        (1 - t) * mutualInfoPMF μ₁ ν + t * mutualInfoPMF μ₂ ν) ∧
    (∀ (μ : X → ℝ) (ν₁ ν₂ : X → Y → ℝ),
      (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ x, μ x ≠ 0 → (∀ y, 0 ≤ ν₁ x y) ∧ ∑ y, ν₁ x y = 1) →
      (∀ x, μ x ≠ 0 → (∀ y, 0 ≤ ν₂ x y) ∧ ∑ y, ν₂ x y = 1) →
      mutualInfoPMF μ (fun x y => (1 - t) * ν₁ x y + t * ν₂ x y) ≤
        (1 - t) * mutualInfoPMF μ ν₁ + t * mutualInfoPMF μ ν₂)

private lemma mutualInfoPMF_eq_entropy {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, μ x ≠ 0 → (∀ y, 0 ≤ ν x y) ∧ ∑ y, ν x y = 1) :
    mutualInfoPMF μ ν =
      (∑ x : X, ∑ y : Y, μ x * (ν x y * Real.log (ν x y))
        - ∑ y : Y, (∑ x : X, μ x * ν x y) * Real.log (∑ x : X, μ x * ν x y)) / Real.log 2 := by
  unfold mutualInfoPMF
  simp only [Real.logb, ← mul_div_assoc]
  have hdiv : ∀ x : X, ∑ y : Y, μ x * ν x y * Real.log (μ x * ν x y / (μ x * ∑ x', μ x' * ν x' y)) / Real.log 2 =
      (∑ y : Y, μ x * ν x y * Real.log (μ x * ν x y / (μ x * ∑ x', μ x' * ν x' y))) / Real.log 2 :=
    fun x => (Finset.sum_div _ _ _).symm
  simp_rw [hdiv, ← Finset.sum_div]
  congr 1
  have hterm : ∀ (x : X) (y : Y),
      μ x * ν x y * Real.log (μ x * ν x y / (μ x * ∑ x', μ x' * ν x' y)) =
      μ x * (ν x y * Real.log (ν x y)) - (μ x * ν x y) * Real.log (∑ x', μ x' * ν x' y) := by
    intro x y
    rcases eq_or_lt_of_le (hμ x) with hμ0 | hμpos
    · rw [← hμ0]; ring
    · have ⟨hν0, _⟩ := hν x hμpos.ne'
      rcases eq_or_lt_of_le (hν0 y) with hνy0 | hνypos
      · rw [← hνy0]; ring
      · have hpy : 0 < ∑ x', μ x' * ν x' y := by
          refine lt_of_lt_of_le (mul_pos hμpos hνypos) ?_
          exact Finset.single_le_sum (f := fun x' => μ x' * ν x' y) (fun x' _ => by
            rcases eq_or_lt_of_le (hμ x') with h0 | hp
            · rw [← h0, zero_mul]
            · exact mul_nonneg hp.le ((hν x' hp.ne').1 y)) (Finset.mem_univ x)
        have hcancel : μ x * ν x y / (μ x * ∑ x', μ x' * ν x' y) = ν x y / ∑ x', μ x' * ν x' y := by
          field_simp [hμpos.ne']
        rw [hcancel, Real.log_div hνypos.ne' hpy.ne']
        ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]

theorem prove_claim_4 : claim_4 := by
  intro X Y _ _ t ht0 ht1
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · -- Part 1: concavity in μ
    intro μ₁ μ₂ ν hμ₁ hμ₁s hμ₂ hμ₂s hν
    let μt : X → ℝ := fun x => (1 - t) * μ₁ x + t * μ₂ x
    have hμt : ∀ x, 0 ≤ μt x := fun x => add_nonneg (mul_nonneg h1t (hμ₁ x)) (mul_nonneg ht0 (hμ₂ x))
    rw [ge_iff_le]
    rw [mutualInfoPMF_eq_entropy μ₁ ν hμ₁ (fun x _ => hν x),
        mutualInfoPMF_eq_entropy μ₂ ν hμ₂ (fun x _ => hν x),
        mutualInfoPMF_eq_entropy μt ν hμt (fun x _ => hν x)]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ hlog2.le
    -- Linear part cancels identically:
    have hlin : ∑ x : X, ∑ y : Y, μt x * (ν x y * Real.log (ν x y)) =
        (1 - t) * (∑ x : X, ∑ y : Y, μ₁ x * (ν x y * Real.log (ν x y))) +
        t * (∑ x : X, ∑ y : Y, μ₂ x * (ν x y * Real.log (ν x y))) := by
      simp only [μt, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    -- Convexity of u ↦ u log u on [0, ∞):
    have hconv_y : ∀ y : Y,
        (∑ x : X, μt x * ν x y) * Real.log (∑ x : X, μt x * ν x y) ≤
        (1 - t) * ((∑ x : X, μ₁ x * ν x y) * Real.log (∑ x : X, μ₁ x * ν x y)) +
        t * ((∑ x : X, μ₂ x * ν x y) * Real.log (∑ x : X, μ₂ x * ν x y)) := by
      intro y
      have hs1 : 0 ≤ ∑ x : X, μ₁ x * ν x y :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hμ₁ x) ((hν x).1 y)
      have hs2 : 0 ≤ ∑ x : X, μ₂ x * ν x y :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hμ₂ x) ((hν x).1 y)
      have hsum_eq : ∑ x : X, μt x * ν x y =
          (1 - t) * (∑ x : X, μ₁ x * ν x y) + t * (∑ x : X, μ₂ x * ν x y) := by
        simp only [μt, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsum_eq]
      -- Use log-sum inequality with a₁ = (1-t) s₁, a₂ = t s₂, b₁ = 1-t, b₂ = t
      have hls := logb_sum_ineq_two (mul_nonneg h1t hs1) (mul_nonneg ht0 hs2) h1t ht0
        (fun h => by by_contra hc; push Not at hc; have h0 : 1 - t = 0 := le_antisymm hc h1t; rw [h0, zero_mul] at h; exact lt_irrefl 0 h)
        (fun h => by by_contra hc; push Not at hc; have h0 : t = 0 := le_antisymm hc ht0; rw [h0, zero_mul] at h; exact lt_irrefl 0 h)
      have hbb : (1 - t) + t = 1 := by ring
      rw [hbb, div_one] at hls
      simp only [Real.logb, ← mul_div_assoc] at hls
      rw [← add_div] at hls
      have hls' := (div_le_div_iff_of_pos_right hlog2).mp hls
      have hterm1 : (1 - t) * (∑ x : X, μ₁ x * ν x y) *
          Real.log ((1 - t) * (∑ x : X, μ₁ x * ν x y) / (1 - t)) =
          (1 - t) * ((∑ x : X, μ₁ x * ν x y) * Real.log (∑ x : X, μ₁ x * ν x y)) := by
        rcases eq_or_lt_of_le h1t with h0 | hpos
        · rw [← h0]; ring
        · rw [mul_div_cancel_left₀ _ hpos.ne']; ring
      have hterm2 : t * (∑ x : X, μ₂ x * ν x y) *
          Real.log (t * (∑ x : X, μ₂ x * ν x y) / t) =
          t * ((∑ x : X, μ₂ x * ν x y) * Real.log (∑ x : X, μ₂ x * ν x y)) := by
        rcases eq_or_lt_of_le ht0 with h0 | hpos
        · rw [← h0]; ring
        · rw [mul_div_cancel_left₀ _ hpos.ne']; ring
      linarith
    have hsum_conv := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hconv_y y)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_conv
    linarith
  · -- Part 2: convexity in ν
    intro μ ν₁ ν₂ hμ hμs hν₁ hν₂
    unfold mutualInfoPMF
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rcases eq_or_lt_of_le (hμ x) with hμ0 | hμpos
    · simp [← hμ0]
    · set σ₁ := ∑ x' : X, μ x' * ν₁ x' y
      set σ₂ := ∑ x' : X, μ x' * ν₂ x' y
      have hσ_eq : ∑ x' : X, μ x' * ((1 - t) * ν₁ x' y + t * ν₂ x' y) =
          (1 - t) * σ₁ + t * σ₂ := by
        simp only [σ₁, σ₂, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x' _ => by ring
      have hν₁_nn : 0 ≤ ν₁ x y := (hν₁ x hμpos.ne').1 y
      have hν₂_nn : 0 ≤ ν₂ x y := (hν₂ x hμpos.ne').1 y
      have hσ₁_nn : 0 ≤ σ₁ := Finset.sum_nonneg fun x' _ => by
        rcases eq_or_lt_of_le (hμ x') with h0 | hp
        · rw [← h0, zero_mul]
        · exact mul_nonneg hp.le ((hν₁ x' hp.ne').1 y)
      have hσ₂_nn : 0 ≤ σ₂ := Finset.sum_nonneg fun x' _ => by
        rcases eq_or_lt_of_le (hμ x') with h0 | hp
        · rw [← h0, zero_mul]
        · exact mul_nonneg hp.le ((hν₂ x' hp.ne').1 y)
      have h1 : (1 - t) * (μ x * ν₁ x y) > 0 → (1 - t) * (μ x * σ₁) > 0 := by
        intro hp
        have h1t_pos : 0 < 1 - t := by
          by_contra hc; push Not at hc; have h0 : 1 - t = 0 := le_antisymm hc h1t
          rw [h0, zero_mul] at hp; exact lt_irrefl 0 hp
        have hν1_pos : 0 < ν₁ x y := by
          by_contra hc; push Not at hc; have h0 : ν₁ x y = 0 := le_antisymm hc hν₁_nn
          rw [h0, mul_zero, mul_zero] at hp; exact lt_irrefl 0 hp
        have hσ1_pos : 0 < σ₁ := lt_of_lt_of_le (mul_pos hμpos hν1_pos)
          (Finset.single_le_sum (f := fun x' => μ x' * ν₁ x' y) (fun x' _ => by
            rcases eq_or_lt_of_le (hμ x') with h0 | hp'
            · rw [← h0, zero_mul]
            · exact mul_nonneg hp'.le ((hν₁ x' hp'.ne').1 y)) (Finset.mem_univ x))
        exact mul_pos h1t_pos (mul_pos hμpos hσ1_pos)
      have h2 : t * (μ x * ν₂ x y) > 0 → t * (μ x * σ₂) > 0 := by
        intro hp
        have ht_pos : 0 < t := by
          by_contra hc; push Not at hc; have h0 : t = 0 := le_antisymm hc ht0
          rw [h0, zero_mul] at hp; exact lt_irrefl 0 hp
        have hν2_pos : 0 < ν₂ x y := by
          by_contra hc; push Not at hc; have h0 : ν₂ x y = 0 := le_antisymm hc hν₂_nn
          rw [h0, mul_zero, mul_zero] at hp; exact lt_irrefl 0 hp
        have hσ2_pos : 0 < σ₂ := lt_of_lt_of_le (mul_pos hμpos hν2_pos)
          (Finset.single_le_sum (f := fun x' => μ x' * ν₂ x' y) (fun x' _ => by
            rcases eq_or_lt_of_le (hμ x') with h0 | hp'
            · rw [← h0, zero_mul]
            · exact mul_nonneg hp'.le ((hν₂ x' hp'.ne').1 y)) (Finset.mem_univ x))
        exact mul_pos ht_pos (mul_pos hμpos hσ2_pos)
      have hls := logb_sum_ineq_two
        (mul_nonneg h1t (mul_nonneg hμpos.le hν₁_nn))
        (mul_nonneg ht0 (mul_nonneg hμpos.le hν₂_nn))
        (mul_nonneg h1t (mul_nonneg hμpos.le hσ₁_nn))
        (mul_nonneg ht0 (mul_nonneg hμpos.le hσ₂_nn))
        h1 h2
      have hlhs : μ x * ((1 - t) * ν₁ x y + t * ν₂ x y) =
          (1 - t) * (μ x * ν₁ x y) + t * (μ x * ν₂ x y) := by ring
      have hden : μ x * ((1 - t) * σ₁ + t * σ₂) =
          (1 - t) * (μ x * σ₁) + t * (μ x * σ₂) := by ring
      have hr1 : (1 - t) * (μ x * ν₁ x y) * Real.logb 2 (((1 - t) * (μ x * ν₁ x y)) / ((1 - t) * (μ x * σ₁))) =
          (1 - t) * (μ x * ν₁ x y * Real.logb 2 (μ x * ν₁ x y / (μ x * σ₁))) := by
        rcases eq_or_lt_of_le h1t with h0 | hpos
        · rw [← h0]; ring
        · rw [mul_div_mul_left _ _ hpos.ne']; ring
      have hr2 : t * (μ x * ν₂ x y) * Real.logb 2 ((t * (μ x * ν₂ x y)) / (t * (μ x * σ₂))) =
          t * (μ x * ν₂ x y * Real.logb 2 (μ x * ν₂ x y / (μ x * σ₂))) := by
        rcases eq_or_lt_of_le ht0 with h0 | hpos
        · rw [← h0]; ring
        · rw [mul_div_mul_left _ _ hpos.ne']; ring
      dsimp only
      rw [hσ_eq, hlhs, hden]
      have hls' : ((1 - t) * (μ x * ν₁ x y) + t * (μ x * ν₂ x y)) *
          Real.logb 2 (((1 - t) * (μ x * ν₁ x y) + t * (μ x * ν₂ x y)) /
            ((1 - t) * (μ x * σ₁) + t * (μ x * σ₂))) ≤
          (1 - t) * (μ x * ν₁ x y * Real.logb 2 (μ x * ν₁ x y / (μ x * σ₁))) +
          t * (μ x * ν₂ x y * Real.logb 2 (μ x * ν₂ x y / (μ x * σ₂))) := by
        linarith
      exact hls'

-- ============================================================================
-- Claim 5: Claim 3.5 (Construction of Lipschitz map into [0, 1]^M)
-- ============================================================================

def claim_5 : Prop :=
  ∀ {X : Type} [MetricSpace X] [CompactSpace X] (ε : ℝ), 0 < ε →
    ∃ (L : ℝ) (M : ℕ) (φ : X → (Fin M → ℝ)),
      0 < L ∧ 1 ≤ M ∧
      (∀ x i, φ x i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x y, dist (φ x) (φ y) ≤ L * dist x y) ∧
      (∀ x y, dist (φ x) (φ y) < 1 → dist x y < ε)

theorem prove_claim_5 : claim_5 := by
  intro X _ _ ε hε
  by_cases hne : Nonempty X
  · have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x (ε / 4) := fun x _ =>
      Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun x : X => Metric.ball x (ε / 4)) (fun x => Metric.isOpen_ball) hcov
    have hs_ne : s.Nonempty := by
      obtain ⟨x₀⟩ := hne
      have hx₀ : x₀ ∈ ⋃ x ∈ s, Metric.ball x (ε / 4) := hs (Set.mem_univ x₀)
      obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp hx₀
      exact ⟨x, hx⟩
    let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let ψ : ℝ → ℝ := fun t => max 0 (min 1 (2 - (4 / ε) * t))
    have hψ_lip : ∀ t₁ t₂ : ℝ, |ψ t₁ - ψ t₂| ≤ (4 / ε) * |t₁ - t₂| := by
      intro t₁ t₂
      have h4 : 0 < 4 / ε := by positivity
      have h1 : |min (1 : ℝ) (2 - (4 / ε) * t₁) - min 1 (2 - (4 / ε) * t₂)| ≤
          |(2 - (4 / ε) * t₁) - (2 - (4 / ε) * t₂)| := abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
      have h2 : |ψ t₁ - ψ t₂| ≤ |min (1 : ℝ) (2 - (4 / ε) * t₁) - min 1 (2 - (4 / ε) * t₂)| :=
        abs_max_sub_max_le_max _ _ _ _ |>.trans (by simp)
      have h3 : |(2 - (4 / ε) * t₁) - (2 - (4 / ε) * t₂)| = (4 / ε) * |t₁ - t₂| := by
        have : (2 - (4 / ε) * t₁) - (2 - (4 / ε) * t₂) = -(4 / ε) * (t₁ - t₂) := by ring
        rw [this, abs_mul, abs_neg, abs_of_pos h4]
      linarith
    let φ : X → (Fin s.card → ℝ) := fun x i => ψ (dist x (e i).1)
    refine ⟨4 / ε, s.card, φ, by positivity, Finset.Nonempty.card_pos hs_ne, ?_, ?_, ?_⟩
    · intro x i
      constructor
      · exact le_max_left 0 _
      · exact max_le (by norm_num) (min_le_left 1 _)
    · intro x y
      rw [dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)]
      intro i
      rw [Real.dist_eq]
      calc |φ x i - φ y i|
        _ ≤ (4 / ε) * |dist x (e i).1 - dist y (e i).1| := hψ_lip _ _
        _ ≤ (4 / ε) * dist x y := mul_le_mul_of_nonneg_left (abs_dist_sub_le x y (e i).1) (by positivity)
    · intro x y hlt
      have hx : x ∈ ⋃ z ∈ s, Metric.ball z (ε / 4) := hs (Set.mem_univ x)
      obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
      let i : Fin s.card := e.symm ⟨z, hz⟩
      have hei : (e i).1 = z := by simp [i]
      have hxz' : dist x (e i).1 < ε / 4 := by rw [hei]; exact Metric.mem_ball.mp hxz
      have hφx : φ x i = 1 := by
        simp only [φ, ψ]
        have h1 : 1 ≤ 2 - (4 / ε) * dist x (e i).1 := by
          have : (4 / ε) * dist x (e i).1 < 1 := by
            have := mul_lt_mul_of_pos_left hxz' (show 0 < 4 / ε by positivity)
            rwa [show (4 / ε) * (ε / 4) = 1 by field_simp] at this
          linarith
        rw [min_eq_left h1, max_eq_right (by norm_num)]
      have hdiff : dist (φ x i) (φ y i) < 1 := lt_of_le_of_lt (dist_le_pi_dist (φ x) (φ y) i) hlt
      rw [hφx, Real.dist_eq] at hdiff
      have hφy_pos : 0 < φ y i := by
        have hle1 : φ y i ≤ 1 := max_le (by norm_num) (min_le_left 1 _)
        rw [abs_of_nonneg (sub_nonneg.mpr hle1)] at hdiff
        linarith
      have hyz : dist y (e i).1 < ε / 2 := by
        by_contra hc
        push Not at hc
        have hle0 : 2 - (4 / ε) * dist y (e i).1 ≤ 0 := by
          have := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4 / ε by positivity)
          have hcalc : (4 / ε) * (ε / 2) = 2 := by field_simp [hε.ne']; ring
          linarith
        have hφy0 : φ y i = 0 := by
          simp only [φ, ψ]
          rw [min_eq_right (hle0.trans (by norm_num)), max_eq_left hle0]
        linarith
      calc dist x y ≤ dist x (e i).1 + dist (e i).1 y := dist_triangle _ _ _
        _ = dist x (e i).1 + dist y (e i).1 := by rw [dist_comm (e i).1 y]
        _ < ε / 4 + ε / 2 := add_lt_add hxz' hyz
        _ < ε := by linarith
  · rw [not_nonempty_iff] at hne
    refine ⟨1, 1, fun x => (hne.false x).elim, by norm_num, le_refl 1,
      fun x => (hne.false x).elim, fun x => (hne.false x).elim, fun x => (hne.false x).elim⟩

-- ============================================================================
-- Shared definitions for Covering Numbers & Tame Growth (Section 2.1, 3.2)
-- ============================================================================

noncomputable def coveringNumber (X : Type*) [MetricSpace X] (ε : ℝ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ ∃ U : Fin n → Set X,
    (∀ i, IsOpen (U i)) ∧ (⋃ i, U i = Set.univ) ∧
    (∀ i, Metric.ediam (U i) < ENNReal.ofReal ε)}

def HasTameGrowth (X : Type*) [MetricSpace X] : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun ε : ℝ => ε ^ δ * Real.logb 2 (coveringNumber X ε : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

-- ============================================================================
-- Claim 6: Lemma 3.10 (Existence of tame-growth metric d' ≤ d)
-- ============================================================================

def claim_6 : Prop :=
  ∀ {X : Type} (m : MetricSpace X), @CompactSpace X m.toUniformSpace.toTopologicalSpace →
    ∃ (m' : MetricSpace X),
      m'.toUniformSpace.toTopologicalSpace = m.toUniformSpace.toTopologicalSpace ∧
      (∀ x y : X, @dist X m'.toDist x y ≤ @dist X m.toDist x y) ∧
      @HasTameGrowth X m'

private lemma coveringNumber_le_of_cover {X : Type*} [MetricSpace X] {ε : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (U : Fin n → Set X) (hopen : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) (hdiam : ∀ i, Metric.ediam (U i) < ENNReal.ofReal ε) :
    coveringNumber X ε ≤ n :=
  Nat.sInf_le ⟨hn, U, hopen, hcov, hdiam⟩

private lemma ediam_ball_le {X : Type*} [MetricSpace X] (x : X) {r : ℝ} (_hr : 0 ≤ r) :
    Metric.ediam (Metric.ball x r) ≤ ENNReal.ofReal (2 * r) := by
  refine Metric.ediam_le fun a ha b hb => ?_
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have ha' : dist a x < r := Metric.mem_ball.mp ha
  have hb' : dist b x < r := Metric.mem_ball.mp hb
  calc dist a b ≤ dist a x + dist x b := dist_triangle a x b
    _ = dist a x + dist b x := by rw [dist_comm x b]
    _ ≤ r + r := add_le_add ha'.le hb'.le
    _ = 2 * r := by ring

private lemma coveringNumber_pos_of_compact {X : Type*} [MetricSpace X] [CompactSpace X]
    {ε : ℝ} (hε : 0 < ε) : 1 ≤ coveringNumber X ε := by
  have hne : {n : ℕ | 1 ≤ n ∧ ∃ U : Fin n → Set X,
      (∀ i, IsOpen (U i)) ∧ (⋃ i, U i = Set.univ) ∧
      (∀ i, Metric.ediam (U i) < ENNReal.ofReal ε)}.Nonempty := by
    by_cases hX : Nonempty X
    · obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
        (fun x : X => Metric.ball x (ε / 3)) (fun x => Metric.isOpen_ball)
        (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
      have hs_ne : s.Nonempty := by
        obtain ⟨x₀⟩ := hX
        obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x₀))
        exact ⟨x, hx⟩
      let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
      refine ⟨s.card, Finset.Nonempty.card_pos hs_ne, fun i => Metric.ball (e i).1 (ε / 3),
        fun _ => Metric.isOpen_ball, ?_, ?_⟩
      · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
        exact ⟨e.symm ⟨z, hz⟩, by simpa using hxz⟩
      · intro i
        calc Metric.ediam (Metric.ball (e i).1 (ε / 3))
          _ ≤ ENNReal.ofReal (2 * (ε / 3)) := ediam_ball_le (e i).1 (by positivity)
          _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)
    · rw [not_nonempty_iff] at hX
      refine ⟨1, le_refl 1, fun _ => ∅, fun _ => isOpen_empty, ?_, fun _ => by
        rw [Metric.ediam_empty]; exact ENNReal.ofReal_pos.mpr hε⟩
      ext x; exact (hX.false x).elim
  exact (Nat.sInf_mem hne).1

private lemma tendsto_rpow_mul_log_sq_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ => ε ^ δ * (Real.log (1 / ε)) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero
  have h1 : Tendsto (fun u : ℝ => (Real.log u) ^ 2 / u ^ δ) atTop (nhds 0) := by
    have h2 : Tendsto (fun u : ℝ => Real.log u / u ^ (δ / 2)) atTop (nhds 0) := by
      simpa [Real.rpow_neg_eq_inv_rpow, div_eq_mul_inv] using
        (isLittleO_log_rpow_atTop (show 0 < δ / 2 by positivity)).tendsto_div_nhds_zero
    have h3 : Tendsto (fun u : ℝ => (Real.log u / u ^ (δ / 2)) ^ 2) atTop (nhds (0 ^ 2)) :=
      h2.pow 2
    rw [zero_pow (by norm_num)] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [div_pow, ← Real.rpow_natCast (u ^ (δ / 2)) 2, ← Real.rpow_mul hu.le]
    have h2d : δ / 2 * (2 : ℕ) = δ := by norm_num
    rw [h2d]
  have hcomp := h1.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp_apply, one_div]
  rw [Real.inv_rpow hε.le, div_inv_eq_mul, mul_comm]

theorem prove_claim_6 : claim_6 := by
  intro X m hcomp
  let d0 : X → X → ℝ := @dist X m.toDist
  let _ : MetricSpace X := m
  have _ : CompactSpace X := hcomp
  by_cases hne : Nonempty X
  · let D : ℝ := Metric.diam (Set.univ : Set X)
    have hD_nn : 0 ≤ D := Metric.diam_nonneg
    let c : ℝ := 1 / (1 + D)
    have hc_pos : 0 < c := by positivity
    have hc_le1 : c ≤ 1 := by
      dsimp [c]; rw [div_le_one (by linarith)]; linarith
    have hd1_le1 : ∀ x y : X, c * d0 x y ≤ 1 := by
      intro x y
      have hxy : d0 x y ≤ D := Metric.dist_le_diam_of_mem isCompact_univ.isBounded
        (Set.mem_univ x) (Set.mem_univ y)
      dsimp [c]; rw [one_div_mul_eq_div, div_le_one (by linarith)]; linarith
    have _ : TopologicalSpace.SeparableSpace X := inferInstance
    obtain ⟨seq, hdense⟩ := TopologicalSpace.exists_dense_seq X
    let term : X → X → ℕ → ℝ := fun x y i =>
      ((1 / 2 : ℝ) ^ (i + 1)) * |c * d0 x (seq i) - c * d0 y (seq i)|
    have hterm_nn : ∀ x y i, 0 ≤ term x y i := fun x y i =>
      mul_nonneg (by positivity) (abs_nonneg _)
    have hterm_le : ∀ x y i, term x y i ≤ ((1 / 2 : ℝ) ^ (i + 1)) * (c * d0 x y) := by
      intro x y i
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← mul_sub, abs_mul, abs_of_pos hc_pos]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x y (seq i)) hc_pos.le
    have hgeom_sum : HasSum (fun i : ℕ => ((1 / 2 : ℝ) ^ (i + 1))) 1 := by
      have h := hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
      have h2 := h.mul_left (1 / 2 : ℝ)
      have heq : (fun i : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i) = fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) := by
        ext i; ring
      rw [heq] at h2
      convert h2 using 1; norm_num
    have hsummable : ∀ x y : X, Summable (term x y) := fun x y =>
      Summable.of_nonneg_of_le (hterm_nn x y) (hterm_le x y) (hgeom_sum.summable.mul_right _)
    let d' : X → X → ℝ := fun x y => ∑' i, term x y i
    have hd'_le : ∀ x y : X, d' x y ≤ c * d0 x y := by
      intro x y
      calc d' x y = ∑' i, term x y i := rfl
        _ ≤ ∑' i, ((1 / 2 : ℝ) ^ (i + 1)) * (c * d0 x y) :=
            (hsummable x y).tsum_le_tsum (hterm_le x y) (hgeom_sum.summable.mul_right _)
        _ = (∑' i, ((1 / 2 : ℝ) ^ (i + 1))) * (c * d0 x y) := tsum_mul_right
        _ = c * d0 x y := by rw [hgeom_sum.tsum_eq, one_mul]
    have hd'_le_d : ∀ x y : X, d' x y ≤ d0 x y := fun x y =>
      (hd'_le x y).trans (mul_le_of_le_one_left dist_nonneg hc_le1)
    have hd'_self : ∀ x : X, d' x x = 0 := fun x => by
      simp [d', term]
    have hd'_comm : ∀ x y : X, d' x y = d' y x := fun x y => by
      simp only [d', term, abs_sub_comm]
    have hd'_tri : ∀ x y z : X, d' x z ≤ d' x y + d' y z := by
      intro x y z
      have hpt : ∀ i, term x z i ≤ term x y i + term y z i := by
        intro i
        dsimp only [term]
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)
      calc d' x z ≤ ∑' i, (term x y i + term y z i) :=
            (hsummable x z).tsum_le_tsum hpt ((hsummable x y).add (hsummable y z))
        _ = d' x y + d' y z := (hsummable x y).tsum_add (hsummable y z)
    have hd'_eq_zero : ∀ x y : X, d' x y = 0 → x = y := by
      intro x y h0
      have hall : ∀ i, term x y i = 0 := fun i =>
        le_antisymm (h0 ▸ (hsummable x y).le_tsum i (fun j _ => hterm_nn x y j)) (hterm_nn x y i)
      have hdist_eq : ∀ i, d0 x (seq i) = d0 y (seq i) := by
        intro i
        have hi := hall i
        simp only [term, mul_eq_zero] at hi
        have hpow : (1 / 2 : ℝ) ^ (i + 1) ≠ 0 := by positivity
        have habs : |c * d0 x (seq i) - c * d0 y (seq i)| = 0 := hi.resolve_left hpow
        have hsub : c * d0 x (seq i) = c * d0 y (seq i) := sub_eq_zero.mp (abs_eq_zero.mp habs)
        exact mul_left_cancel₀ hc_pos.ne' hsub
      by_contra hxy
      have hpos : 0 < d0 x y := dist_pos.mpr hxy
      obtain ⟨i, hxz⟩ := Metric.denseRange_iff.mp hdense x (d0 x y / 2) (by positivity)
      have hyz : d0 y (seq i) = d0 x (seq i) := (hdist_eq i).symm
      have htri : d0 x y ≤ d0 x (seq i) + d0 y (seq i) := by
        dsimp only [d0]; rw [dist_comm y (seq i)]; exact dist_triangle x (seq i) y
      linarith
    have hcont_d0 : ∀ i : ℕ, @Continuous X ℝ m.toUniformSpace.toTopologicalSpace _
        (fun x => c * d0 x (seq i)) := fun i =>
      continuous_const.mul (continuous_id.dist continuous_const)
    let m'_raw : MetricSpace X :=
      { dist := d'
        dist_self := hd'_self
        dist_comm := hd'_comm
        dist_triangle := hd'_tri
        eq_of_dist_eq_zero := @hd'_eq_zero }
    have hcont_id : @Continuous X X m.toUniformSpace.toTopologicalSpace
        m'_raw.toUniformSpace.toTopologicalSpace id := by
      rw [@Metric.continuous_iff X X m.toPseudoMetricSpace m'_raw.toPseudoMetricSpace]
      intro x ε hε
      exact ⟨ε, hε, fun y hy => lt_of_le_of_lt (hd'_le_d y x) hy⟩
    have ht2' : @T2Space X m'_raw.toUniformSpace.toTopologicalSpace := by
      let _ := m'_raw; exact inferInstance
    let hhomeo : @Homeomorph X X m.toUniformSpace.toTopologicalSpace
        m'_raw.toUniformSpace.toTopologicalSpace :=
      @Continuous.homeoOfEquivCompactToT2 X X m.toUniformSpace.toTopologicalSpace
        m'_raw.toUniformSpace.toTopologicalSpace hcomp ht2' (Equiv.refl X) hcont_id
    have htop_eq : m'_raw.toUniformSpace.toTopologicalSpace = m.toUniformSpace.toTopologicalSpace :=
      TopologicalSpace.ext_iff.mpr fun s => by
        have h1 := (@Homeomorph.isOpen_preimage X X m.toUniformSpace.toTopologicalSpace
          m'_raw.toUniformSpace.toTopologicalSpace hhomeo s).symm
        have hpre : (hhomeo : X → X) ⁻¹' s = s := by
          ext x
          change (Equiv.refl X) x ∈ s ↔ x ∈ s
          rfl
        rwa [hpre] at h1
    refine ⟨m'_raw, htop_eq, hd'_le_d, ?_⟩
    intro δ hδ
    have hcov_bound : ∀ ε : ℝ, 0 < ε → ε < 1 →
        (@coveringNumber X m'_raw ε : ℝ) ≤
          (⌈4 / ε⌉₊ : ℝ) ^ (Nat.clog 2 ⌈4 / ε⌉₊ + 1) := by
      intro ε hε hε1
      let M : ℕ := ⌈4 / ε⌉₊
      have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
      have hM_ge : 4 / ε ≤ (M : ℝ) := Nat.le_ceil _
      let K : ℕ := Nat.clog 2 M + 1
      have h2K : (M : ℝ) < (2 : ℝ) ^ K := by
        have h1 : M ≤ 2 ^ (Nat.clog 2 M) := Nat.le_pow_clog (by norm_num) M
        have h2 : 2 ^ (Nat.clog 2 M) < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
        exact_mod_cast lt_of_le_of_lt h1 h2
      have htail : (1 / 2 : ℝ) ^ K < ε / 4 := by
        rw [one_div_pow, one_div, inv_lt_comm₀ (by positivity) (by positivity)]
        calc (ε / 4)⁻¹ = 4 / ε := by field_simp
          _ ≤ (M : ℝ) := hM_ge
          _ < (2 : ℝ) ^ K := h2K
      let box : (Fin K → Fin M) → Set X := fun idx =>
        {x : X | ∀ i : Fin K,
          ((idx i : ℕ) : ℝ) * (ε / 4) - ε / 8 < c * d0 x (seq i.1) ∧
          c * d0 x (seq i.1) < ((idx i : ℕ) : ℝ) * (ε / 4) + 3 * ε / 8}
      have hcard : Fintype.card (Fin K → Fin M) = M ^ K := by simp
      let eBox : Fin (M ^ K) ≃ (Fin K → Fin M) :=
        (Fintype.equivFinOfCardEq hcard).symm
      have hopen : ∀ j : Fin (M ^ K),
          @IsOpen X m'_raw.toUniformSpace.toTopologicalSpace (box (eBox j)) := by
        intro j
        rw [htop_eq]
        have heq : box (eBox j) = ⋂ i : Fin K,
            (fun x : X => c * d0 x (seq i.1)) ⁻¹'
              Set.Ioo (((eBox j i : ℕ) : ℝ) * (ε / 4) - ε / 8)
                      (((eBox j i : ℕ) : ℝ) * (ε / 4) + 3 * ε / 8) := by
          ext x; simp [box]
        rw [heq]
        refine @isOpen_iInter_of_finite _ _ m.toUniformSpace.toTopologicalSpace _ _ fun i => ?_
        exact @Continuous.isOpen_preimage X ℝ m.toUniformSpace.toTopologicalSpace _ _ (hcont_d0 i.1) _ isOpen_Ioo
      have hcover : (⋃ j : Fin (M ^ K), box (eBox j)) = Set.univ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        let idx : Fin K → Fin M := fun i =>
          ⟨min (M - 1) ⌊c * d0 x (seq i.1) / (ε / 4)⌋₊,
            lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos (by norm_num))⟩
        refine ⟨eBox.symm idx, ?_⟩
        rw [Equiv.apply_symm_apply]
        intro i
        set u := c * d0 x (seq i.1)
        have hu0 : 0 ≤ u := mul_nonneg hc_pos.le (@dist_nonneg X m.toPseudoMetricSpace x (seq i.1))
        have hu1 : u ≤ 1 := hd1_le1 x (seq i.1)
        set q := ⌊u / (ε / 4)⌋₊
        have hq_le : (q : ℝ) ≤ u / (ε / 4) := Nat.floor_le (div_nonneg hu0 (by positivity))
        have hq_lt : u / (ε / 4) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
        have hq_mul_le : (q : ℝ) * (ε / 4) ≤ u := (le_div_iff₀ (by positivity)).mp hq_le
        have hq_mul_gt : u < ((q : ℝ) + 1) * (ε / 4) := (div_lt_iff₀ (by positivity)).mp hq_lt
        have hidx_le_q : ((idx i : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast min_le_right (M - 1) q
        constructor
        · have : ((idx i : ℕ) : ℝ) * (ε / 4) ≤ u :=
            (mul_le_mul_of_nonneg_right hidx_le_q (by positivity)).trans hq_mul_le
          linarith
        · by_cases hqm : q ≤ M - 1
          · have hidx_eq : ((idx i : ℕ) : ℝ) = (q : ℝ) := by
              change ((min (M - 1) q : ℕ) : ℝ) = (q : ℝ)
              rw [min_eq_right hqm]
            rw [hidx_eq]; linarith
          · have hidx_eq : ((idx i : ℕ) : ℝ) = ((M - 1 : ℕ) : ℝ) := by
              change ((min (M - 1) q : ℕ) : ℝ) = ((M - 1 : ℕ) : ℝ)
              rw [min_eq_left (by omega)]
            rw [hidx_eq, Nat.cast_sub hM_pos, Nat.cast_one]
            have hM1 : 1 ≤ (M : ℝ) * (ε / 4) := by
              have := mul_le_mul_of_nonneg_right hM_ge (show 0 ≤ ε / 4 by positivity)
              rwa [show (4 / ε) * (ε / 4) = 1 by field_simp [hε.ne']] at this
            linarith
      have hdiam : ∀ j : Fin (M ^ K),
          @Metric.ediam X m'_raw.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist (box (eBox j)) <
            ENNReal.ofReal ε := by
        intro j
        have hle_ed : @Metric.ediam X m'_raw.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist (box (eBox j)) ≤
            ENNReal.ofReal (3 * ε / 4) := by
          refine @Metric.ediam_le X (box (eBox j)) m'_raw.toUniformSpace.toTopologicalSpace
            m'_raw.toPseudoMetricSpace.toPseudoEMetricSpace.toWeakPseudoEMetricSpace _ fun x hx y hy => ?_
          rw [@edist_dist X m'_raw.toPseudoMetricSpace]
          apply ENNReal.ofReal_le_ofReal
          have hsplit : d' x y = (∑ i ∈ Finset.range K, term x y i) + ∑' i : ℕ, term x y (i + K) := by
            exact ((hsummable x y).sum_add_tsum_nat_add K).symm
          have hhead : ∑ i ∈ Finset.range K, term x y i ≤ ε / 2 := by
            have hpt : ∀ i ∈ Finset.range K, term x y i ≤ ((1 / 2 : ℝ) ^ (i + 1)) * (ε / 2) := by
              intro i hi
              have hiK : i < K := Finset.mem_range.mp hi
              have hxi := hx ⟨i, hiK⟩
              have hyi := hy ⟨i, hiK⟩
              dsimp only at hxi hyi
              dsimp only [term]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [abs_le]
              constructor <;> linarith
            calc ∑ i ∈ Finset.range K, term x y i
              _ ≤ ∑ i ∈ Finset.range K, ((1 / 2 : ℝ) ^ (i + 1)) * (ε / 2) := Finset.sum_le_sum hpt
              _ = (∑ i ∈ Finset.range K, ((1 / 2 : ℝ) ^ (i + 1))) * (ε / 2) := (Finset.sum_mul _ _ _).symm
              _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
                  (le_trans (hgeom_sum.summable.sum_le_tsum (Finset.range K) (fun _ _ => by positivity))
                    (le_of_eq hgeom_sum.tsum_eq))
                  (by positivity)
              _ = ε / 2 := one_mul _
          have htail_sum : ∑' i : ℕ, term x y (i + K) ≤ ε / 4 := by
            have hpt : ∀ i : ℕ, term x y (i + K) ≤ ((1 / 2 : ℝ) ^ K) * ((1 / 2 : ℝ) ^ (i + 1)) := by
              intro i
              have h1 := hterm_le x y (i + K)
              have h2 : c * d0 x y ≤ 1 := hd1_le1 x y
              have hpow : (1 / 2 : ℝ) ^ (i + K + 1) = (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ (i + 1) := by
                rw [← pow_add]; congr 1; omega
              calc term x y (i + K)
                _ ≤ (1 / 2 : ℝ) ^ (i + K + 1) * (c * d0 x y) := h1
                _ ≤ (1 / 2 : ℝ) ^ (i + K + 1) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
                _ = (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ (i + 1) := by rw [mul_one, hpow]
            calc ∑' i : ℕ, term x y (i + K)
              _ ≤ ∑' i : ℕ, ((1 / 2 : ℝ) ^ K) * ((1 / 2 : ℝ) ^ (i + 1)) :=
                  ((hsummable x y).comp_injective (add_left_injective K)).tsum_le_tsum hpt
                    (hgeom_sum.summable.mul_left _)
              _ = ((1 / 2 : ℝ) ^ K) * ∑' i : ℕ, ((1 / 2 : ℝ) ^ (i + 1)) := tsum_mul_left
              _ = (1 / 2 : ℝ) ^ K := by rw [hgeom_sum.tsum_eq, mul_one]
              _ ≤ ε / 4 := htail.le
          change d' x y ≤ 3 * ε / 4
          linarith
        exact lt_of_le_of_lt hle_ed ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))
      have hMK_pos : 1 ≤ M ^ K := Nat.one_le_pow K M hM_pos
      have hle := @coveringNumber_le_of_cover X m'_raw ε (M ^ K) hMK_pos
        (fun j => box (eBox j)) hopen hcover hdiam
      exact_mod_cast hle
    have hcomp' : @CompactSpace X m'_raw.toUniformSpace.toTopologicalSpace := by
      rwa [htop_eq]
    have hlow : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (0 : ℝ) ≤ ε ^ δ * Real.logb 2 (@coveringNumber X m'_raw ε : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have h1 : 1 ≤ @coveringNumber X m'_raw ε :=
        @coveringNumber_pos_of_compact X m'_raw hcomp' ε hε
      have h1r : (1 : ℝ) ≤ (@coveringNumber X m'_raw ε : ℝ) := by exact_mod_cast h1
      exact mul_nonneg (Real.rpow_nonneg hε.le δ) (Real.logb_nonneg (by norm_num) h1r)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hup : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ε ^ δ * Real.logb 2 (@coveringNumber X m'_raw ε : ℝ) ≤
          (100 / (Real.log 2) ^ 2) * (ε ^ δ * (Real.log (1 / ε)) ^ 2) := by
      have hmem : Set.Ioo (0 : ℝ) (1 / 16) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [hmem] with ε ⟨hε0, hε16⟩
      have hε1 : ε < 1 := by linarith
      have h1_le : (1 : ℝ) ≤ (@coveringNumber X m'_raw ε : ℝ) := by
        exact_mod_cast @coveringNumber_pos_of_compact X m'_raw hcomp' ε hε0
      have hbound := hcov_bound ε hε0 hε1
      set M : ℕ := ⌈4 / ε⌉₊
      set K : ℕ := Nat.clog 2 M + 1
      have hM_le : (M : ℝ) ≤ 5 / ε := by
        have hlt : (M : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
        have h1e : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
        have h5e : 4 / ε + 1 / ε = 5 / ε := by ring
        linarith
      have hM_pos : (0 : ℝ) < (M : ℝ) := by
        have : 4 / ε ≤ (M : ℝ) := Nat.le_ceil _
        linarith [show (0 : ℝ) < 4 / ε by positivity]
      have hinv_ge : (16 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
      have hlog_inv_ge : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) (by linarith)
      have hlog_inv_ge2 : 2 ≤ Real.log (1 / ε) := by
        have : Real.exp 2 < 16 := by
          have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
            _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
            _ < 3 * 3 := mul_lt_mul he he.le (Real.exp_pos 1) (by norm_num)
            _ < 16 := by norm_num
        calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
          _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos 2) (by linarith)
      have hlogM_le : Real.log (M : ℝ) ≤ 3 * Real.log (1 / ε) := by
        calc Real.log (M : ℝ) ≤ Real.log (5 / ε) := Real.log_le_log hM_pos hM_le
          _ = Real.log (5 * (1 / ε)) := by ring_nf
          _ = Real.log 5 + Real.log (1 / ε) := Real.log_mul (by norm_num) (by positivity)
          _ ≤ Real.log (1 / ε) + Real.log (1 / ε) := by
              gcongr; linarith
          _ ≤ 3 * Real.log (1 / ε) := by linarith
      have hlogbM : Real.logb 2 (M : ℝ) ≤ 3 * Real.log (1 / ε) / Real.log 2 := by
        rw [Real.logb]
        exact div_le_div_of_nonneg_right hlogM_le hlog2.le
      have hK_le : (K : ℝ) ≤ 6 * Real.log (1 / ε) / Real.log 2 := by
        have hclog_le : (Nat.clog 2 M : ℝ) ≤ Real.logb 2 (M : ℝ) + 1 := by
          by_cases hc0 : Nat.clog 2 M = 0
          · rw [hc0, Nat.cast_zero]
            have hM1' : (1 : ℝ) ≤ (M : ℝ) := by
              have : 4 / ε ≤ (M : ℝ) := Nat.le_ceil _
              have : 1 ≤ 4 / ε := by rw [le_div_iff₀ hε0]; linarith
              linarith
            linarith [Real.logb_nonneg (b := 2) (by norm_num) hM1']
          · have hcpos : 1 ≤ Nat.clog 2 M := Nat.one_le_iff_ne_zero.mpr hc0
            have hpow_lt : (2 : ℕ) ^ (Nat.clog 2 M - 1) < M :=
              (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (Nat.sub_lt hcpos (by norm_num))
            have hpow_ltr : (2 : ℝ) ^ (Nat.clog 2 M - 1 : ℕ) < (M : ℝ) := by exact_mod_cast hpow_lt
            have hlb := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpow_ltr
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlb
            rw [Nat.cast_sub hcpos, Nat.cast_one] at hlb
            linarith
        have hK_eq : (K : ℝ) = (Nat.clog 2 M : ℝ) + 1 := by simp [K]
        rw [hK_eq]
        have h2_le : (2 : ℝ) ≤ 3 * Real.log (1 / ε) / Real.log 2 := by
          rw [le_div_iff₀ hlog2]
          linarith
        have hsum3 : 3 * Real.log (1 / ε) / Real.log 2 + 3 * Real.log (1 / ε) / Real.log 2 =
            6 * Real.log (1 / ε) / Real.log 2 := by ring
        linarith
      have hlog_cov : Real.logb 2 (@coveringNumber X m'_raw ε : ℝ) ≤
          (100 / (Real.log 2) ^ 2) * (Real.log (1 / ε)) ^ 2 := by
        calc Real.logb 2 (@coveringNumber X m'_raw ε : ℝ)
          _ ≤ Real.logb 2 ((M : ℝ) ^ K) :=
              Real.logb_le_logb_of_le (by norm_num) (by linarith) hbound
          _ = (K : ℝ) * Real.logb 2 (M : ℝ) := Real.logb_pow 2 (M : ℝ) K
          _ ≤ (6 * Real.log (1 / ε) / Real.log 2) * (3 * Real.log (1 / ε) / Real.log 2) :=
              mul_le_mul hK_le hlogbM
                (Real.logb_nonneg (by norm_num) (by
                  have : 4 / ε ≤ (M : ℝ) := Nat.le_ceil _
                  have : 1 ≤ 4 / ε := by rw [le_div_iff₀ hε0]; linarith
                  linarith))
                (by positivity)
          _ = (18 / (Real.log 2) ^ 2) * (Real.log (1 / ε)) ^ 2 := by ring
          _ ≤ (100 / (Real.log 2) ^ 2) * (Real.log (1 / ε)) ^ 2 := by
              have hsq : 0 ≤ (Real.log (1 / ε)) ^ 2 := sq_nonneg _
              have hdiv : 18 / (Real.log 2) ^ 2 ≤ 100 / (Real.log 2) ^ 2 :=
                div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
              exact mul_le_mul_of_nonneg_right hdiv hsq
      have heδ : 0 ≤ ε ^ δ := Real.rpow_nonneg hε0.le δ
      calc ε ^ δ * Real.logb 2 (@coveringNumber X m'_raw ε : ℝ)
        _ ≤ ε ^ δ * ((100 / (Real.log 2) ^ 2) * (Real.log (1 / ε)) ^ 2) :=
            mul_le_mul_of_nonneg_left hlog_cov heδ
        _ = (100 / (Real.log 2) ^ 2) * (ε ^ δ * (Real.log (1 / ε)) ^ 2) := by ring
    have htend_up : Tendsto (fun ε : ℝ => (100 / (Real.log 2) ^ 2) * (ε ^ δ * (Real.log (1 / ε)) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (tendsto_rpow_mul_log_sq_zero hδ).const_mul (100 / (Real.log 2) ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_up hlow hup
  · rw [not_nonempty_iff] at hne
    refine ⟨m, rfl, fun x => (hne.false x).elim, ?_⟩
    intro δ hδ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcov1 : coveringNumber X ε = 1 :=
      le_antisymm
        (coveringNumber_le_of_cover (le_refl 1) (fun _ => ∅) (fun _ => isOpen_empty)
          (by ext x; exact (hne.false x).elim)
          (fun _ => by rw [Metric.ediam_empty]; exact ENNReal.ofReal_pos.mpr hε))
        (coveringNumber_pos_of_compact hε)
    simp [hcov1]


-- ============================================================================
-- Shared definitions for Section 3.1 & Section 4 (Hausdorff content, weighted content)
-- ============================================================================

noncomputable def diamPow {X : Type*} [MetricSpace X] (s : ℝ) (E : Set X) : ENNReal :=
  if E = ∅ then 0 else (Metric.ediam E) ^ s

noncomputable def hausdorffContent (X : Type*) [MetricSpace X] (δ s : ℝ) : ENNReal :=
  ⨅ (E : ℕ → Set X) (_ : (⋃ n, E n) = Set.univ)
    (_ : ∀ n, Metric.ediam (E n) < ENNReal.ofReal δ),
    ∑' n, diamPow s (E n)

noncomputable def weightedHausdorffContent (X : Type*) [MetricSpace X] (δ s : ℝ) : ENNReal :=
  ⨅ (E : ℕ → Set X) (c : ℕ → ℝ) (_ : ∀ n, 0 < c n)
    (_ : ∀ n, Metric.ediam (E n) < ENNReal.ofReal δ)
    (_ : ∀ x : X, (1 : ENNReal) ≤ ∑' n, if x ∈ E n then ENNReal.ofReal (c n) else 0),
    ∑' n, ENNReal.ofReal (c n) * diamPow s (E n)

noncomputable def hausdorffDimScale (X : Type*) [MetricSpace X] (δ : ℝ) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ (1 : ENNReal) ≤ hausdorffContent X δ s}

-- Helper lemmas for diamPow and Finite Vitali covering

private lemma diamPow_empty {X : Type*} [MetricSpace X] (s : ℝ) :
    diamPow s (∅ : Set X) = 0 := by
  simp [diamPow]

private lemma diamPow_le_of_ediam_le {X : Type*} [MetricSpace X] {s : ℝ} (hs : 0 ≤ s)
    {E : Set X} {d : ENNReal} (hd : Metric.ediam E ≤ d) :
    diamPow s E ≤ d ^ s := by
  unfold diamPow
  split_ifs with h
  · exact bot_le
  · exact ENNReal.rpow_le_rpow hd hs

private lemma diamPow_mono {X : Type*} [MetricSpace X] {s : ℝ} (hs : 0 ≤ s)
    {E F : Set X} (h : E ⊆ F) : diamPow s E ≤ diamPow s F := by
  unfold diamPow
  by_cases hE : E = ∅
  · simp [hE]
  · have hF : F ≠ ∅ := fun hF0 => hE (Set.eq_empty_of_subset h hF0)
    simp only [hE, hF, ↓reduceIte]
    exact ENNReal.rpow_le_rpow (Metric.ediam_mono h) hs

private lemma hausdorffContent_le {X : Type*} [MetricSpace X] {δ s : ℝ}
    (E : ℕ → Set X) (hcov : (⋃ n, E n) = Set.univ)
    (hdiam : ∀ n, Metric.ediam (E n) < ENNReal.ofReal δ) :
    hausdorffContent X δ s ≤ ∑' n, diamPow s (E n) :=
  (iInf_le _ E).trans ((iInf_le _ hcov).trans (iInf_le _ hdiam))

private lemma weightedHausdorffContent_le {X : Type*} [MetricSpace X] {δ s : ℝ}
    (E : ℕ → Set X) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (hdiam : ∀ n, Metric.ediam (E n) < ENNReal.ofReal δ)
    (hcov : ∀ x : X, (1 : ENNReal) ≤ ∑' n, if x ∈ E n then ENNReal.ofReal (c n) else 0) :
    weightedHausdorffContent X δ s ≤ ∑' n, ENNReal.ofReal (c n) * diamPow s (E n) :=
  (iInf_le _ E).trans ((iInf_le _ c).trans ((iInf_le _ hc).trans ((iInf_le _ hdiam).trans (iInf_le _ hcov))))

private lemma hausdorffContent_le_finset {X ι : Type*} [MetricSpace X]
    {δ s : ℝ} (hδ : 0 < δ) (I : Finset ι) (U : ι → Set X)
    (hcov : (Set.univ : Set X) ⊆ ⋃ i ∈ I, U i)
    (hdiam : ∀ i ∈ I, Metric.ediam (U i) < ENNReal.ofReal δ) :
    hausdorffContent X δ s ≤ ∑ i ∈ I, diamPow s (U i) := by
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let E : ℕ → Set X := fun n => if h : n < I.card then U (e ⟨n, h⟩).1 else ∅
  have hEcov : (⋃ n, E n) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    let k : Fin I.card := e.symm ⟨i, hi⟩
    refine ⟨k.1, ?_⟩
    simp only [E, k.2, ↓reduceDIte]
    have hk : (e ⟨k.1, k.2⟩).1 = i := by
      have : (⟨k.1, k.2⟩ : Fin I.card) = k := Fin.eta k k.2
      rw [this]; simp [k]
    rwa [hk]
  have hEdiam : ∀ n, Metric.ediam (E n) < ENNReal.ofReal δ := by
    intro n
    simp only [E]
    split_ifs with h
    · exact hdiam (e ⟨n, h⟩).1 (e ⟨n, h⟩).2
    · rw [Metric.ediam_empty]; exact ENNReal.ofReal_pos.mpr hδ
  refine (hausdorffContent_le E hEcov hEdiam).trans (le_of_eq ?_)
  have htsum : ∑' n : ℕ, diamPow s (E n) = ∑ n ∈ Finset.range I.card, diamPow s (E n) := by
    apply tsum_eq_sum
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [E, not_lt.mpr hn, diamPow_empty]
  rw [htsum]
  have h1' : ∑ n ∈ Finset.range I.card, diamPow s (E n) = ∑ k : Fin I.card, diamPow s (U (e k).1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => diamPow s (E n)) I.card]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [E, k.2]
  rw [h1', Equiv.sum_comp e (fun i : I => diamPow s (U i.1)), Finset.sum_coe_sort I (fun i => diamPow s (U i))]

private lemma finite_vitali_balls {X ι : Type*} [MetricSpace X]
    (s : Finset ι) (x : ι → X) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 < r i) :
    ∃ I ⊆ s,
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Metric.ball (x i) (r i)) (Metric.ball (x j) (r j))) ∧
      (⋃ i ∈ s, Metric.ball (x i) (r i)) ⊆ ⋃ i ∈ I, Metric.ball (x i) (3 * r i) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image s r hs
      let s' := s.filter (fun j => Disjoint (Metric.ball (x i₀) (r i₀)) (Metric.ball (x j) (r j)))
      have hs'_sub : s' ⊆ s := Finset.filter_subset _ s
      have hi₀_not : i₀ ∉ s' := by
        simp only [s', Finset.mem_filter, not_and]
        intro _ hdisj
        exact Set.disjoint_left.mp hdisj
          (Metric.mem_ball_self (hr i₀ hi₀)) (Metric.mem_ball_self (hr i₀ hi₀))
      have hcard_lt : s'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hs'_sub, fun h => hi₀_not (h ▸ hi₀)⟩)
      obtain ⟨I', hI'_sub, hI'_disj, hI'_cov⟩ :=
        ih s'.card hcard_lt s' (fun j hj => hr j (hs'_sub hj)) rfl
      refine ⟨insert i₀ I', Finset.insert_subset hi₀ (hI'_sub.trans hs'_sub), ?_, ?_⟩
      · intro i hi j hj hij
        simp only [Finset.mem_insert] at hi hj
        rcases hi with rfl | hi'
        · rcases hj with rfl | hj'
          · exact absurd rfl hij
          · exact (Finset.mem_filter.mp (hI'_sub hj')).2
        · rcases hj with rfl | hj'
          · exact (Finset.mem_filter.mp (hI'_sub hi')).2.symm
          · exact hI'_disj i hi' j hj' hij
      · intro y hy
        obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp hy
        by_cases hjs' : j ∈ s'
        · have hy' : y ∈ ⋃ k ∈ I', Metric.ball (x k) (3 * r k) :=
            hI'_cov (Set.mem_iUnion₂.mpr ⟨j, hjs', hyj⟩)
          obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.mp hy'
          exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_insert_of_mem hk, hyk⟩
        · have hnotdisj : ¬ Disjoint (Metric.ball (x i₀) (r i₀)) (Metric.ball (x j) (r j)) := by
            intro hd; exact hjs' (Finset.mem_filter.mpr ⟨hj, hd⟩)
          rw [Set.not_disjoint_iff] at hnotdisj
          obtain ⟨z, hzi₀, hzj⟩ := hnotdisj
          refine Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ I', ?_⟩
          rw [Metric.mem_ball] at hyj hzi₀ hzj ⊢
          have hrj : r j ≤ r i₀ := hmax j hj
          calc dist y (x i₀) ≤ dist y (x j) + dist (x j) (x i₀) := dist_triangle _ _ _
            _ ≤ dist y (x j) + (dist (x j) z + dist z (x i₀)) := by linarith [dist_triangle (x j) z (x i₀)]
            _ = dist y (x j) + (dist z (x j) + dist z (x i₀)) := by rw [dist_comm (x j) z]
            _ < r j + (r j + r i₀) := add_lt_add hyj (add_lt_add hzj hzi₀)
            _ ≤ 3 * r i₀ := by linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨∅, Finset.Subset.refl _, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩

-- ============================================================================
-- Claim 7: Claim 4.2 (Weighted finite open-ball Vitali covering inequality)
-- ============================================================================

def claim_7 : Prop :=
  ∀ {X : Type} [MetricSpace X] [CompactSpace X] (δ s : ℝ) (N m : ℕ)
    (a : Fin N → ℕ) (x : Fin N → X) (r : Fin N → ℝ),
    0 < δ → 0 ≤ s → 1 ≤ m → (∀ n, 1 ≤ a n) → (∀ n, 0 ≤ r n ∧ r n < δ) →
    (∀ y : X, m ≤ ∑ n : Fin N, if y ∈ Metric.ball (x n) (r n) then a n else 0) →
    hausdorffContent X (6 * δ) s ≤
      ((m : ENNReal)⁻¹) * (6 : ENNReal) ^ s * ∑ n : Fin N, (a n : ENNReal) * (ENNReal.ofReal (r n)) ^ s

private lemma hausdorffContent_weighted_balls_aux {X : Type*} [MetricSpace X]
    {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (N : ℕ)
    (x : Fin N → X) (r : Fin N → ℝ) (hr : ∀ n, 0 ≤ r n ∧ r n < δ) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (a : Fin N → ℕ),
      (∀ y : X, m ≤ ∑ n : Fin N, if y ∈ Metric.ball (x n) (r n) then a n else 0) →
      (m : ENNReal) * hausdorffContent X (6 * δ) s ≤
        (6 : ENNReal) ^ s * ∑ n : Fin N, (a n : ENNReal) * (ENNReal.ofReal (r n)) ^ s := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro _ a hcov
    let active : Finset (Fin N) := Finset.univ.filter (fun n => 0 < a n ∧ 0 < r n)
    have hact_cov : (Set.univ : Set X) ⊆ ⋃ n ∈ active, Metric.ball (x n) (r n) := by
      intro y _
      have hpos : 0 < ∑ n : Fin N, if y ∈ Metric.ball (x n) (r n) then a n else 0 :=
        lt_of_lt_of_le (Nat.succ_pos k) (hcov y)
      obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      split_ifs at hn with hy
      · have han : 0 < a n := Nat.pos_of_ne_zero hn
        have hrn : 0 < r n := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hy)
        exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, han, hrn⟩, hy⟩
      · exact absurd rfl hn
    obtain ⟨I, hI_sub, hI_disj, hI_cov⟩ :=
      finite_vitali_balls active x r (fun n hn => (Finset.mem_filter.mp hn).2.2)
    have hI_ball_bound : hausdorffContent X (6 * δ) s ≤
        (6 : ENNReal) ^ s * ∑ n ∈ I, (ENNReal.ofReal (r n)) ^ s := by
      have h1 : hausdorffContent X (6 * δ) s ≤ ∑ n ∈ I, diamPow s (Metric.ball (x n) (3 * r n)) := by
        apply hausdorffContent_le_finset (by positivity) I (fun n => Metric.ball (x n) (3 * r n))
          (hact_cov.trans hI_cov)
        intro n hn
        have hrn := hr n
        calc Metric.ediam (Metric.ball (x n) (3 * r n))
          _ ≤ ENNReal.ofReal (2 * (3 * r n)) := ediam_ball_le (x n) (by linarith)
          _ = ENNReal.ofReal (6 * r n) := by ring_nf
          _ < ENNReal.ofReal (6 * δ) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      refine h1.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hrn := hr n
      calc diamPow s (Metric.ball (x n) (3 * r n))
        _ ≤ (ENNReal.ofReal (2 * (3 * r n))) ^ s :=
            diamPow_le_of_ediam_le hs (ediam_ball_le (x n) (by linarith))
        _ = (ENNReal.ofReal (6 * r n)) ^ s := by ring_nf
        _ = ((6 : ENNReal) * ENNReal.ofReal (r n)) ^ s := by
            rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ = (6 : ENNReal) ^ s * (ENNReal.ofReal (r n)) ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · change (1 : ENNReal) * hausdorffContent X (6 * δ) s ≤ _
      rw [one_mul]
      refine hI_ball_bound.trans ?_
      gcongr
      calc ∑ n ∈ I, (ENNReal.ofReal (r n)) ^ s
        _ ≤ ∑ n ∈ I, (a n : ENNReal) * (ENNReal.ofReal (r n)) ^ s := by
            refine Finset.sum_le_sum fun n hn => ?_
            have han : 1 ≤ a n := (Finset.mem_filter.mp (hI_sub hn)).2.1
            have h1a : (1 : ENNReal) ≤ (a n : ENNReal) := by exact_mod_cast han
            calc (ENNReal.ofReal (r n)) ^ s = 1 * (ENNReal.ofReal (r n)) ^ s := (one_mul _).symm
              _ ≤ (a n : ENNReal) * (ENNReal.ofReal (r n)) ^ s := by gcongr
        _ ≤ ∑ n : Fin N, (a n : ENNReal) * (ENNReal.ofReal (r n)) ^ s :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => bot_le)
    · let a' : Fin N → ℕ := fun n => if n ∈ I then a n - 1 else a n
      have hcov' : ∀ y : X, k ≤ ∑ n : Fin N, if y ∈ Metric.ball (x n) (r n) then a' n else 0 := by
        intro y
        have hy_sum := hcov y
        have hdiff : (∑ n : Fin N, if y ∈ Metric.ball (x n) (r n) then a n else 0) ≤
            (∑ n : Fin N, if y ∈ Metric.ball (x n) (r n) then a' n else 0) +
            ∑ n ∈ I, if y ∈ Metric.ball (x n) (r n) then 1 else 0 := by
          have h1 : ∑ n ∈ I, (if y ∈ Metric.ball (x n) (r n) then 1 else 0) =
              ∑ n : Fin N, if n ∈ I then (if y ∈ Metric.ball (x n) (r n) then 1 else 0) else 0 := by
            rw [← Finset.sum_filter (p := fun n => n ∈ I)]
            congr 1; ext n; simp
          rw [h1, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun n _ => ?_
          dsimp only [a']
          by_cases hnI : n ∈ I <;> by_cases hyn : y ∈ Metric.ball (x n) (r n) <;> simp [hnI, hyn]
          have han : 1 ≤ a n := (Finset.mem_filter.mp (hI_sub hnI)).2.1
          omega
        have hatmost1 : ∑ n ∈ I, (if y ∈ Metric.ball (x n) (r n) then (1 : ℕ) else 0) ≤ 1 := by
          by_cases hex : ∃ n ∈ I, y ∈ Metric.ball (x n) (r n)
          · obtain ⟨n₀, hn₀, hyn₀⟩ := hex
            rw [Finset.sum_eq_single n₀]
            · simp [hyn₀]
            · intro n hn hne
              have hnot : y ∉ Metric.ball (x n) (r n) := fun hyn =>
                Set.disjoint_left.mp (hI_disj n hn n₀ hn₀ hne) hyn hyn₀
              simp [hnot]
            · intro h; exact absurd hn₀ h
          · push Not at hex
            have h0 : ∑ n ∈ I, (if y ∈ Metric.ball (x n) (r n) then (1 : ℕ) else 0) = 0 :=
              Finset.sum_eq_zero fun n hn => by simp [hex n hn]
            omega
        omega
      have hih := ih hk_pos a' hcov'
      have hsum_eq : (∑ n : Fin N, (a' n : ENNReal) * (ENNReal.ofReal (r n)) ^ s) +
          (∑ n ∈ I, (ENNReal.ofReal (r n)) ^ s) =
          ∑ n : Fin N, (a n : ENNReal) * (ENNReal.ofReal (r n)) ^ s := by
        have hI_sum : ∑ n ∈ I, (ENNReal.ofReal (r n)) ^ s =
            ∑ n : Fin N, if n ∈ I then (ENNReal.ofReal (r n)) ^ s else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext n; simp
        rw [hI_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only [a']
        by_cases hnI : n ∈ I
        · simp only [hnI, ↓reduceIte]
          have han : 1 ≤ a n := (Finset.mem_filter.mp (hI_sub hnI)).2.1
          rw [← add_one_mul]
          congr 1
          exact_mod_cast Nat.sub_add_cancel han
        · simp [hnI]
      calc ((k + 1 : ℕ) : ENNReal) * hausdorffContent X (6 * δ) s
        _ = (k : ENNReal) * hausdorffContent X (6 * δ) s + hausdorffContent X (6 * δ) s := by
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        _ ≤ (6 : ENNReal) ^ s * ∑ n : Fin N, (a' n : ENNReal) * (ENNReal.ofReal (r n)) ^ s +
            (6 : ENNReal) ^ s * ∑ n ∈ I, (ENNReal.ofReal (r n)) ^ s :=
            add_le_add hih hI_ball_bound
        _ = (6 : ENNReal) ^ s * ((∑ n : Fin N, (a' n : ENNReal) * (ENNReal.ofReal (r n)) ^ s) +
            ∑ n ∈ I, (ENNReal.ofReal (r n)) ^ s) := (mul_add _ _ _).symm
        _ = (6 : ENNReal) ^ s * ∑ n : Fin N, (a n : ENNReal) * (ENNReal.ofReal (r n)) ^ s := by
            rw [hsum_eq]

theorem prove_claim_7 : claim_7 := by
  intro X _ _ δ s N m a x r hδ hs hm _ hr hcov
  have haux := hausdorffContent_weighted_balls_aux hδ hs N x r hr m hm a hcov
  have hm0 : (m : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmtop : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
  calc hausdorffContent X (6 * δ) s
    _ = (m : ENNReal)⁻¹ * ((m : ENNReal) * hausdorffContent X (6 * δ) s) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hm0 hmtop, one_mul]
    _ ≤ (m : ENNReal)⁻¹ * ((6 : ENNReal) ^ s * ∑ n : Fin N, (a n : ENNReal) * (ENNReal.ofReal (r n)) ^ s) := by
        gcongr
    _ = (m : ENNReal)⁻¹ * (6 : ENNReal) ^ s * ∑ n : Fin N, (a n : ENNReal) * (ENNReal.ofReal (r n)) ^ s := by
        rw [mul_assoc]

-- ============================================================================
-- Claim 8: Lemma 4.1 (Weighted Hausdorff measure inequality H_{6δ}^s ≤ 6^s λ_δ^s)
-- ============================================================================

def claim_8 : Prop :=
  ∀ {X : Type} [MetricSpace X] [CompactSpace X] (δ s : ℝ),
    0 < δ → 0 ≤ s →
    hausdorffContent X (6 * δ) s ≤ (6 : ENNReal) ^ s * weightedHausdorffContent X δ s

private lemma exists_radius_approx {d δ c s ε : ℝ} (_hd0 : 0 ≤ d) (hd : d < δ)
    (_hc : 0 < c) (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ r : ℝ, d < r ∧ r < δ ∧ c * r ^ s < c * d ^ s + ε := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · refine ⟨(d + δ) / 2, by linarith, by linarith, ?_⟩
    simp only [Real.rpow_zero, mul_one]; linarith
  · have hcont : ContinuousAt (fun u : ℝ => c * u ^ s) d :=
      continuousAt_const.mul (Real.continuousAt_rpow_const d s (Or.inr hs_pos.le))
    have hev := hcont.eventually (Iio_mem_nhds (show c * d ^ s < c * d ^ s + ε by linarith))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨η, hη, hball⟩ := hev
    let r := d + min ((δ - d) / 2) (η / 2)
    have hr1 : d < r := by
      have : 0 < min ((δ - d) / 2) (η / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hr2 : r < δ := by
      have : min ((δ - d) / 2) (η / 2) ≤ (δ - d) / 2 := min_le_left _ _
      linarith
    have hr3 : dist r d < η := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : min ((δ - d) / 2) (η / 2) ≤ η / 2 := min_le_right _ _
      linarith
    exact ⟨r, hr1, hr2, hball hr3⟩

theorem prove_claim_8 : claim_8 := by
  intro X _ _ δ s hδ hs
  have h6pos : (6 : ENNReal) ^ s ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have h6top : (6 : ENNReal) ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs (by norm_num)
  unfold weightedHausdorffContent
  rw [ENNReal.mul_iInf_of_ne h6pos h6top]
  refine le_iInf fun E => ?_
  rw [ENNReal.mul_iInf_of_ne h6pos h6top]
  refine le_iInf fun c => ?_
  rw [ENNReal.mul_iInf_of_ne h6pos h6top]
  refine le_iInf fun hc => ?_
  rw [ENNReal.mul_iInf_of_ne h6pos h6top]
  refine le_iInf fun hdiam => ?_
  rw [ENNReal.mul_iInf_of_ne h6pos h6top]
  refine le_iInf fun hsum => ?_
  set S : ENNReal := ∑' n, ENNReal.ofReal (c n) * diamPow s (E n)
  by_cases hStop : S = ⊤
  · rw [hStop, ENNReal.mul_top h6pos]
    exact le_top
  · have hbound : ∀ (ε t : ℝ), 0 < ε → 0 < t → t < 1 →
        hausdorffContent X (6 * δ) s ≤
          (ENNReal.ofReal t)⁻¹ * (6 : ENNReal) ^ s * (S + ENNReal.ofReal ε) := by
      intro ε t hε ht0 ht1
      have hex_ball : ∀ n : ℕ, (E n).Nonempty → ∃ (x₀ : X) (r : ℝ),
          0 ≤ r ∧ r < δ ∧ E n ⊆ Metric.ball x₀ r ∧
          ENNReal.ofReal (c n) * (ENNReal.ofReal r) ^ s ≤
            ENNReal.ofReal (c n) * diamPow s (E n) + ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) := by
        intro n hEn
        have hne_En : E n ≠ ∅ := Set.nonempty_iff_ne_empty.mp hEn
        obtain ⟨x₀, hx₀⟩ := hEn
        have hdn_lt : Metric.ediam (E n) < ENNReal.ofReal δ := hdiam n
        have hdn_top : Metric.ediam (E n) ≠ ⊤ := ne_top_of_lt hdn_lt
        set dn : ℝ := (Metric.ediam (E n)).toReal
        have hdn_nn : 0 ≤ dn := ENNReal.toReal_nonneg
        have hdn_lt_δ : dn < δ := by
          have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hdn_lt
          rwa [ENNReal.toReal_ofReal hδ.le] at this
        obtain ⟨r, hdr, hrδ, hr_est⟩ :=
          exists_radius_approx hdn_nn hdn_lt_δ (hc n) hs (show 0 < ε * (1 / 2 : ℝ) ^ (n + 1) by positivity)
        refine ⟨x₀, r, by linarith, hrδ, ?_, ?_⟩
        · intro y hy
          rw [Metric.mem_ball]
          have hle : edist y x₀ ≤ Metric.ediam (E n) := Metric.edist_le_ediam_of_mem hy hx₀
          rw [edist_dist] at hle
          have hle' : dist y x₀ ≤ dn := by
            have := ENNReal.toReal_mono hdn_top hle
            rwa [ENNReal.toReal_ofReal dist_nonneg] at this
          linarith
        · have hdiam_eq : diamPow s (E n) = ENNReal.ofReal (dn ^ s) := by
            simp only [diamPow, hne_En, ↓reduceIte]
            rw [← ENNReal.ofReal_rpow_of_nonneg hdn_nn hs, ENNReal.ofReal_toReal hdn_top]
          rw [hdiam_eq, ENNReal.ofReal_rpow_of_nonneg (by linarith) hs,
              ← ENNReal.ofReal_mul (hc n).le, ← ENNReal.ofReal_mul (hc n).le,
              ← ENNReal.ofReal_add (mul_nonneg (hc n).le (Real.rpow_nonneg hdn_nn s)) (by positivity)]
          exact ENNReal.ofReal_le_ofReal hr_est.le
      let B : ℕ → Set X := fun n =>
        if h : (E n).Nonempty then Metric.ball (hex_ball n h).choose (hex_ball n h).choose_spec.choose else ∅
      have hB_open : ∀ n, IsOpen (B n) := by
        intro n; dsimp only [B]; split_ifs
        · exact Metric.isOpen_ball
        · exact isOpen_empty
      have hEB : ∀ n, E n ⊆ B n := by
        intro n; dsimp only [B]; split_ifs with h
        · exact (hex_ball n h).choose_spec.choose_spec.2.2.1
        · rw [Set.not_nonempty_iff_eq_empty.mp h]
      let U : ℕ → Set X := fun N =>
        {x : X | t < ∑ n ∈ Finset.range N, if x ∈ B n then c n else 0}
      have hU_open : ∀ N, IsOpen (U N) := by
        intro N
        rw [isOpen_iff_mem_nhds]
        intro x hx
        let Sx := (Finset.range N).filter (fun n => x ∈ B n)
        have hopen_int : IsOpen (⋂ n ∈ Sx, B n) :=
          isOpen_biInter_finset fun n _ => hB_open n
        have hx_int : x ∈ ⋂ n ∈ Sx, B n :=
          Set.mem_iInter₂.mpr fun n hn => (Finset.mem_filter.mp hn).2
        refine Filter.mem_of_superset (hopen_int.mem_nhds hx_int) ?_
        intro y hy
        show t < ∑ n ∈ Finset.range N, if y ∈ B n then c n else 0
        have hle : ∑ n ∈ Finset.range N, (if x ∈ B n then c n else 0) ≤
            ∑ n ∈ Finset.range N, (if y ∈ B n then c n else 0) := by
          refine Finset.sum_le_sum fun n hn => ?_
          by_cases hxn : x ∈ B n
          · have hyn : y ∈ B n := Set.mem_iInter₂.mp hy n (Finset.mem_filter.mpr ⟨hn, hxn⟩)
            simp [hxn, hyn]
          · simp only [hxn, ↓reduceIte]
            split_ifs
            · exact (hc n).le
            · exact le_refl 0
        exact lt_of_lt_of_le hx hle
      have hU_cov : (Set.univ : Set X) ⊆ ⋃ N : ℕ, U N := by
        intro x _
        have h1 : (1 : ENNReal) ≤ ∑' n, if x ∈ B n then ENNReal.ofReal (c n) else 0 := by
          refine (hsum x).trans ?_
          refine tsum_le_tsum fun n => ?_
          by_cases hxn : x ∈ E n
          · simp [hxn, hEB n hxn]
          · simp [hxn]
        have hlt : ENNReal.ofReal t < ∑' n, if x ∈ B n then ENNReal.ofReal (c n) else 0 :=
          lt_of_lt_of_le (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ht1) h1
        rw [ENNReal.tsum_eq_iSup_nat] at hlt
        obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt
        refine Set.mem_iUnion.mpr ⟨N, ?_⟩
        show t < ∑ n ∈ Finset.range N, if x ∈ B n then c n else 0
        have hsum_eq : ∑ n ∈ Finset.range N, (if x ∈ B n then ENNReal.ofReal (c n) else 0) =
            ENNReal.ofReal (∑ n ∈ Finset.range N, if x ∈ B n then c n else 0) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => by split_ifs; exact (hc n).le; exact le_refl 0)]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> simp
        rw [hsum_eq] at hN
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mp hN
      obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
      let N : ℕ := F.sup id
      have hU_mono : ∀ M₁ M₂, M₁ ≤ M₂ → U M₁ ⊆ U M₂ := by
        intro M₁ M₂ hle x hx
        show t < ∑ n ∈ Finset.range M₂, if x ∈ B n then c n else 0
        refine lt_of_lt_of_le hx ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          (fun n _ _ => by split_ifs; exact (hc n).le; exact le_refl 0)
      have hUN : ∀ x : X, t < ∑ n ∈ Finset.range N, if x ∈ B n then c n else 0 := by
        intro x
        obtain ⟨M, hMF, hxM⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
        exact hU_mono M N (Finset.le_sup (f := id) hMF) hxM
      let I_ne := (Finset.range N).filter (fun n => (E n).Nonempty)
      have hUN_ne : ∀ x : X, t < ∑ n ∈ I_ne, if x ∈ B n then c n else 0 := by
        intro x
        have heq : ∑ n ∈ I_ne, (if x ∈ B n then c n else 0) =
            ∑ n ∈ Finset.range N, if x ∈ B n then c n else 0 := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
          have hemp : ¬ (E n).Nonempty := fun h => hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
          have hBemp : B n = ∅ := by simp [B, hemp]
          simp [hBemp]
        rw [heq]; exact hUN x
      let goodSubsets := I_ne.powerset.filter (fun S => t < ∑ n ∈ S, c n)
      let η : ℝ := if h : goodSubsets.Nonempty then
          (goodSubsets.image (fun S => (∑ n ∈ S, c n) - t)).min' (h.image _)
        else 1
      have hη_pos : 0 < η := by
        dsimp only [η]
        split_ifs with h
        · rw [Finset.lt_min'_iff]
          intro v hv
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hv
          linarith [(Finset.mem_filter.mp hS).2]
        · norm_num
      have hη_le : ∀ x : X, η ≤ (∑ n ∈ I_ne, if x ∈ B n then c n else 0) - t := by
        intro x
        let Sx := I_ne.filter (fun n => x ∈ B n)
        have hSx_sum : ∑ n ∈ Sx, c n = ∑ n ∈ I_ne, if x ∈ B n then c n else 0 := by
          rw [Finset.sum_filter]
        have hSx_good : Sx ∈ goodSubsets := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
          rw [hSx_sum]; exact hUN_ne x
        have hne : goodSubsets.Nonempty := ⟨Sx, hSx_good⟩
        dsimp only [η]
        simp only [hne, ↓reduceDIte, ← hSx_sum]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hSx_good)
      have hcard_pos : (0 : ℝ) < (I_ne.card : ℝ) + 1 :=
        add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
      have hex_rat : ∀ n : ℕ, ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) ≤ c n ∧
          c n - (q : ℝ) < η / ((I_ne.card : ℝ) + 1) := by
        intro n
        have hlo : max 0 (c n - η / ((I_ne.card : ℝ) + 1)) < c n :=
          max_lt (hc n) (by linarith [div_pos hη_pos hcard_pos])
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
        exact ⟨q, lt_of_le_of_lt (le_max_left _ _) hq1, hq2.le,
          by linarith [lt_of_le_of_lt (le_max_right _ _) hq1]⟩
      let b : ℕ → ℚ := fun n => (hex_rat n).choose
      have hb_pos : ∀ n, 0 < (b n : ℝ) := fun n => (hex_rat n).choose_spec.1
      have hb_le : ∀ n, (b n : ℝ) ≤ c n := fun n => (hex_rat n).choose_spec.2.1
      have hb_diff : ∀ n, c n - (b n : ℝ) < η / ((I_ne.card : ℝ) + 1) :=
        fun n => (hex_rat n).choose_spec.2.2
      have hUN_rat : ∀ x : X, t < ∑ n ∈ I_ne, if x ∈ B n then (b n : ℝ) else 0 := by
        intro x
        have hdiff : (∑ n ∈ I_ne, if x ∈ B n then c n else 0) -
            (∑ n ∈ I_ne, if x ∈ B n then (b n : ℝ) else 0) < η := by
          rw [← Finset.sum_sub_distrib]
          calc ∑ n ∈ I_ne, ((if x ∈ B n then c n else 0) - (if x ∈ B n then (b n : ℝ) else 0))
            _ ≤ ∑ _n ∈ I_ne, (η / ((I_ne.card : ℝ) + 1)) := by
                refine Finset.sum_le_sum fun n _ => ?_
                split_ifs
                · exact (hb_diff n).le
                · rw [sub_self]; exact div_nonneg hη_pos.le hcard_pos.le
            _ = (I_ne.card : ℝ) * (η / ((I_ne.card : ℝ) + 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ < η := by
                rw [mul_div_assoc', div_lt_iff₀ hcard_pos]
                linarith
        linarith [hη_le x]
      let p : ℕ := ∏ n ∈ I_ne, (b n).den
      have hp_pos : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun n _ => (b n).den_nz)
      have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
      let eI : Fin I_ne.card ≃ I_ne := (Fintype.equivFinOfCardEq (Fintype.card_coe I_ne)).symm
      have hpb_nat : ∀ n ∈ I_ne, ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) = (p : ℝ) * (b n : ℝ) := by
        intro n hn
        have hdvd : (b n).den ∣ p := Finset.dvd_prod_of_mem _ hn
        obtain ⟨q, hq⟩ := hdvd
        have hnum_pos : 0 < (b n).num := Rat.num_pos.mpr (by exact_mod_cast hb_pos n)
        have hq_pos : 0 < q := by
          by_contra hc0; push Not at hc0
          have : q = 0 := Nat.le_zero.mp hc0
          rw [this, mul_zero] at hq
          omega
        refine ⟨(b n).num.toNat * q, Nat.mul_pos (Int.lt_toNat.mpr hnum_pos) hq_pos, ?_⟩
        have hnum_eq : ((b n).num.toNat : ℝ) = ((b n).num : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
        rw [Nat.cast_mul, hnum_eq, hq, Nat.cast_mul, Rat.cast_def]
        have hden_ne : ((b n).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (b n).den_nz
        field_simp [hden_ne]
      let a : Fin I_ne.card → ℕ := fun i => (hpb_nat (eI i).1 (eI i).2).choose
      have ha_pos : ∀ i, 1 ≤ a i := fun i => (hpb_nat (eI i).1 (eI i).2).choose_spec.1
      have ha_eq : ∀ i, (a i : ℝ) = (p : ℝ) * (b (eI i).1 : ℝ) :=
        fun i => (hpb_nat (eI i).1 (eI i).2).choose_spec.2
      let m : ℕ := ⌈(p : ℝ) * t⌉₊
      have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hp_pos_r ht0)).ne'
      have hm_ge : (p : ℝ) * t ≤ (m : ℝ) := Nat.le_ceil _
      let xC : Fin I_ne.card → X := fun i =>
        (hex_ball (eI i).1 (Finset.mem_filter.mp (eI i).2).2).choose
      let rC : Fin I_ne.card → ℝ := fun i =>
        (hex_ball (eI i).1 (Finset.mem_filter.mp (eI i).2).2).choose_spec.choose
      have hrC : ∀ i, 0 ≤ rC i ∧ rC i < δ := fun i =>
        ⟨(hex_ball (eI i).1 (Finset.mem_filter.mp (eI i).2).2).choose_spec.choose_spec.1,
         (hex_ball (eI i).1 (Finset.mem_filter.mp (eI i).2).2).choose_spec.choose_spec.2.1⟩
      have hB_eq : ∀ i, B (eI i).1 = Metric.ball (xC i) (rC i) := fun i => by
        dsimp only [B, xC, rC]
        simp only [(Finset.mem_filter.mp (eI i).2).2, ↓reduceDIte]
      have hcov_m : ∀ y : X, m ≤ ∑ i : Fin I_ne.card, if y ∈ Metric.ball (xC i) (rC i) then a i else 0 := by
        intro y
        have hy_gt : (p : ℝ) * t < ((∑ i : Fin I_ne.card, if y ∈ Metric.ball (xC i) (rC i) then a i else 0 : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          have hsum_eq : (∑ i : Fin I_ne.card, ((if y ∈ Metric.ball (xC i) (rC i) then a i else 0 : ℕ) : ℝ)) =
              (p : ℝ) * ∑ n ∈ I_ne, if y ∈ B n then (b n : ℝ) else 0 := by
            rw [Finset.mul_sum, ← Finset.sum_coe_sort I_ne, ← Equiv.sum_comp eI]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hB_eq i]
            split_ifs
            · exact ha_eq i
            · simp
          rw [hsum_eq]
          exact mul_lt_mul_of_pos_left (hUN_rat y) hp_pos_r
        exact Nat.ceil_le.mpr hy_gt.le
      have h7 := prove_claim_7 δ s I_ne.card m a xC rC hδ hs hm_pos ha_pos hrC hcov_m
      have hm_inv_le : (m : ENNReal)⁻¹ ≤ (ENNReal.ofReal ((p : ℝ) * t))⁻¹ := by
        apply ENNReal.inv_le_inv.mpr
        rw [← ENNReal.ofReal_natCast m]
        exact ENNReal.ofReal_le_ofReal hm_ge
      have hsum_le : ∑ i : Fin I_ne.card, (a i : ENNReal) * (ENNReal.ofReal (rC i)) ^ s ≤
          ENNReal.ofReal (p : ℝ) * (S + ENNReal.ofReal ε) := by
        have hstep : ∀ i : Fin I_ne.card,
            (a i : ENNReal) * (ENNReal.ofReal (rC i)) ^ s ≤
              ENNReal.ofReal (p : ℝ) * (ENNReal.ofReal (c (eI i).1) * diamPow s (E (eI i).1) +
                ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ ((eI i).1 + 1))) := by
          intro i
          have ha_enn : (a i : ENNReal) = ENNReal.ofReal (p : ℝ) * ENNReal.ofReal (b (eI i).1 : ℝ) := by
            rw [← ENNReal.ofReal_natCast (a i), ha_eq i, ENNReal.ofReal_mul hp_pos_r.le]
          rw [ha_enn, mul_assoc]
          gcongr
          have hbc : ENNReal.ofReal (b (eI i).1 : ℝ) ≤ ENNReal.ofReal (c (eI i).1) :=
            ENNReal.ofReal_le_ofReal (hb_le (eI i).1)
          calc ENNReal.ofReal (b (eI i).1 : ℝ) * (ENNReal.ofReal (rC i)) ^ s
            _ ≤ ENNReal.ofReal (c (eI i).1) * (ENNReal.ofReal (rC i)) ^ s := by gcongr
            _ ≤ _ := (hex_ball (eI i).1 (Finset.mem_filter.mp (eI i).2).2).choose_spec.choose_spec.2.2.2
        calc ∑ i : Fin I_ne.card, (a i : ENNReal) * (ENNReal.ofReal (rC i)) ^ s
          _ ≤ ∑ i : Fin I_ne.card, ENNReal.ofReal (p : ℝ) *
                (ENNReal.ofReal (c (eI i).1) * diamPow s (E (eI i).1) +
                  ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ ((eI i).1 + 1))) := Finset.sum_le_sum fun i _ => hstep i
          _ = ENNReal.ofReal (p : ℝ) * ∑ i : Fin I_ne.card,
                (ENNReal.ofReal (c (eI i).1) * diamPow s (E (eI i).1) +
                  ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ ((eI i).1 + 1))) := (Finset.mul_sum _ _ _).symm
          _ = ENNReal.ofReal (p : ℝ) * ∑ n ∈ I_ne,
                (ENNReal.ofReal (c n) * diamPow s (E n) +
                  ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1))) := by
                congr 1
                rw [Equiv.sum_comp eI (fun n : I_ne =>
                  ENNReal.ofReal (c n.1) * diamPow s (E n.1) + ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n.1 + 1))),
                  Finset.sum_coe_sort I_ne (fun n =>
                  ENNReal.ofReal (c n) * diamPow s (E n) + ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)))]
          _ = ENNReal.ofReal (p : ℝ) * ((∑ n ∈ I_ne, ENNReal.ofReal (c n) * diamPow s (E n)) +
                ∑ n ∈ I_ne, ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1))) := by rw [Finset.sum_add_distrib]
          _ ≤ ENNReal.ofReal (p : ℝ) * (S + ENNReal.ofReal ε) := by
                gcongr
                · exact sum_le_tsum I_ne
                · have hgeom : HasSum (fun n : ℕ => ε * (1 / 2 : ℝ) ^ (n + 1)) ε := by
                    have h := hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
                      (show (1 / 2 : ℝ) < 1 by norm_num)
                    have h2 := (h.mul_left (1 / 2 : ℝ)).mul_left ε
                    have heq : (fun n : ℕ => ε * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n)) =
                        fun n : ℕ => ε * (1 / 2 : ℝ) ^ (n + 1) := by ext n; ring
                    rw [heq] at h2
                    convert h2 using 1; ring
                  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
                  exact ENNReal.ofReal_le_ofReal
                    (le_trans (hgeom.summable.sum_le_tsum I_ne (fun _ _ => by positivity))
                      (le_of_eq hgeom.tsum_eq))
      have hpinv : (ENNReal.ofReal ((p : ℝ) * t))⁻¹ * ENNReal.ofReal (p : ℝ) = (ENNReal.ofReal t)⁻¹ := by
        rw [ENNReal.ofReal_mul hp_pos_r.le, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hp_pos_r).ne')
            (Or.inl ENNReal.ofReal_ne_top)]
        rw [mul_comm (ENNReal.ofReal (p : ℝ))⁻¹, mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp_pos_r).ne' ENNReal.ofReal_ne_top, mul_one]
      calc hausdorffContent X (6 * δ) s
        _ ≤ (m : ENNReal)⁻¹ * (6 : ENNReal) ^ s * ∑ i : Fin I_ne.card, (a i : ENNReal) * (ENNReal.ofReal (rC i)) ^ s := h7
        _ ≤ (ENNReal.ofReal ((p : ℝ) * t))⁻¹ * (6 : ENNReal) ^ s * (ENNReal.ofReal (p : ℝ) * (S + ENNReal.ofReal ε)) := by
            gcongr
        _ = ((ENNReal.ofReal ((p : ℝ) * t))⁻¹ * ENNReal.ofReal (p : ℝ)) * (6 : ENNReal) ^ s * (S + ENNReal.ofReal ε) := by
            ring
        _ = (ENNReal.ofReal t)⁻¹ * (6 : ENNReal) ^ s * (S + ENNReal.ofReal ε) := by rw [hpinv]
    have hbound_t : ∀ t : ℝ, 0 < t → t < 1 →
        ENNReal.ofReal t * hausdorffContent X (6 * δ) s ≤ (6 : ENNReal) ^ s * S := by
      intro t ht0 ht1
      have hle_add : ∀ ε : ℝ, 0 < ε →
          ENNReal.ofReal t * hausdorffContent X (6 * δ) s ≤
            (6 : ENNReal) ^ s * S + (6 : ENNReal) ^ s * ENNReal.ofReal ε := by
        intro ε hε
        have hb := hbound ε t hε ht0 ht1
        have hmul : ENNReal.ofReal t * hausdorffContent X (6 * δ) s ≤
            ENNReal.ofReal t * ((ENNReal.ofReal t)⁻¹ * (6 : ENNReal) ^ s * (S + ENNReal.ofReal ε)) := by gcongr
        have hcancel : ENNReal.ofReal t * ((ENNReal.ofReal t)⁻¹ * (6 : ENNReal) ^ s * (S + ENNReal.ofReal ε)) =
            (6 : ENNReal) ^ s * S + (6 : ENNReal) ^ s * ENNReal.ofReal ε := by
          rw [← mul_assoc, ← mul_assoc,
              ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ht0).ne' ENNReal.ofReal_ne_top,
              one_mul, mul_add]
        rwa [hcancel] at hmul
      apply ENNReal.le_of_forall_pos_le_add
      intro η hη _
      let ε : ℝ := (η / (6 : ENNReal) ^ s).toReal
      have hε_pos : 0 < ε := by
        dsimp only [ε]
        apply ENNReal.toReal_pos
        · exact (ENNReal.div_pos (ENNReal.coe_pos.mpr hη).ne' h6top).ne'
        · exact ENNReal.div_ne_top ENNReal.coe_ne_top h6pos
      have hε_eq : (6 : ENNReal) ^ s * ENNReal.ofReal ε = (η : ENNReal) := by
        dsimp only [ε]
        rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top ENNReal.coe_ne_top h6pos)]
        rw [ENNReal.mul_div_cancel h6pos h6top]
      rw [← hε_eq]
      exact hle_add ε hε_pos
    have h6S_fin : (6 : ENNReal) ^ s * S ≠ ⊤ := ENNReal.mul_ne_top h6top hStop
    have hH_fin : hausdorffContent X (6 * δ) s ≠ ⊤ := by
      have h1 := hbound_t (1 / 2) (by norm_num) (by norm_num)
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'] at h1
      exact h6S_fin (top_le_iff.mp h1)
    rw [← ENNReal.toReal_le_toReal hH_fin h6S_fin]
    by_contra hlt
    push Not at hlt
    set A := (hausdorffContent X (6 * δ) s).toReal
    set B := ((6 : ENNReal) ^ s * S).toReal
    have hA_pos : 0 < A := lt_of_le_of_lt ENNReal.toReal_nonneg hlt
    let t : ℝ := (B / A + 1) / 2
    have ht0 : 0 < t := by
      have : 0 ≤ B / A := div_nonneg ENNReal.toReal_nonneg hA_pos.le
      dsimp only [t]; linarith
    have ht1 : t < 1 := by
      have : B / A < 1 := (div_lt_one hA_pos).mpr hlt
      dsimp only [t]; linarith
    have htA : B < t * A := by
      have : ((B / A + 1) / 2) * A = (B + A) / 2 := by field_simp [hA_pos.ne']
      dsimp only [t]; linarith
    have hle := hbound_t t ht0 ht1
    have hle' := ENNReal.toReal_mono h6S_fin hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0.le] at hle'
    linarith

-- ============================================================================
-- Claim 9: Lemma 4.3 (Howroyd-Frostman lemma)
-- ============================================================================

def claim_9 : Prop :=
  ∀ {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (δ s : ℝ), 0 < δ → 0 ≤ s →
    ∃ (μ : Measure X),
      μ Set.univ = weightedHausdorffContent X δ s ∧
      ∀ E : Set X, Metric.ediam E < ENNReal.ofReal δ → μ E ≤ diamPow s E

private lemma weightedHausdorffContent_ne_top_of_compact {X : Type*} [MetricSpace X] [CompactSpace X]
    {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    weightedHausdorffContent X δ s ≠ ⊤ := by
  by_cases hX : Nonempty X
  · obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
      (fun x : X => Metric.ball x (δ / 3)) (fun x => Metric.isOpen_ball)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
    let e : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
    let E : ℕ → Set X := fun n => if h : n < F.card then Metric.ball (e ⟨n, h⟩).1 (δ / 3) else ∅
    have hdiam : ∀ n, Metric.ediam (E n) < ENNReal.ofReal δ := by
      intro n; dsimp only [E]; split_ifs with h
      · exact (ediam_ball_le _ (by positivity)).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith))
      · rw [Metric.ediam_empty]; exact ENNReal.ofReal_pos.mpr hδ
    have hcov : ∀ x : X, (1 : ENNReal) ≤ ∑' n, if x ∈ E n then ENNReal.ofReal (1 : ℝ) else 0 := by
      intro x
      obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
      let k : Fin F.card := e.symm ⟨z, hz⟩
      have hxk : x ∈ E k.1 := by
        simp only [E, k.2, ↓reduceDIte]
        have : (e ⟨k.1, k.2⟩).1 = z := by
          have hk : (⟨k.1, k.2⟩ : Fin F.card) = k := Fin.eta k k.2
          rw [hk]; simp [k]
        rwa [this]
      calc (1 : ENNReal) = if x ∈ E k.1 then ENNReal.ofReal (1 : ℝ) else 0 := by simp [hxk]
        _ ≤ ∑' n, if x ∈ E n then ENNReal.ofReal (1 : ℝ) else 0 := le_tsum (fun n => if x ∈ E n then ENNReal.ofReal (1 : ℝ) else 0) k.1
    have hle : weightedHausdorffContent X δ s ≤ ∑' n, ENNReal.ofReal (1 : ℝ) * diamPow s (E n) :=
      weightedHausdorffContent_le E (fun _ => 1) (fun _ => by norm_num) hdiam hcov
    have hfin : ∑' n, ENNReal.ofReal (1 : ℝ) * diamPow s (E n) < ⊤ := by
      rw [tsum_eq_sum (s := Finset.range F.card) (fun n hn => by
        simp only [Finset.mem_range, not_lt] at hn
        simp [E, not_lt.mpr hn, diamPow_empty])]
      refine ENNReal.sum_lt_top.mpr fun n _ => ?_
      rw [ENNReal.ofReal_one, one_mul]
      exact lt_of_le_of_lt (diamPow_le_of_ediam_le hs (hdiam n).le)
        (ENNReal.rpow_lt_top_of_nonneg hs ENNReal.ofReal_ne_top)
    exact ne_top_of_le_ne_top hfin.ne hle
  · rw [not_nonempty_iff] at hX
    have h0 : weightedHausdorffContent X δ s = 0 := by
      apply le_antisymm _ bot_le
      refine (weightedHausdorffContent_le (fun _ => ∅) (fun _ => 1) (fun _ => by norm_num)
        (fun _ => by rw [Metric.ediam_empty]; exact ENNReal.ofReal_pos.mpr hδ)
        (fun x => (hX.false x).elim)).trans ?_
      simp [diamPow_empty]
    simp [h0]

theorem prove_claim_9 : claim_9 := by
  intro X _ _ _ _ δ s hδ hs
  let pENN : CompactlySupportedContinuousMap X ℝ → ENNReal := fun f =>
    ⨅ (E : ℕ → Set X) (c : ℕ → ℝ) (_ : ∀ n, 0 < c n)
      (_ : ∀ n, Metric.ediam (E n) < ENNReal.ofReal δ)
      (_ : ∀ x : X, ENNReal.ofReal (f x) ≤ ∑' n, if x ∈ E n then ENNReal.ofReal (c n) else 0),
      ∑' n, ENNReal.ofReal (c n) * diamPow s (E n)
  have hpENN_le : ∀ (f : CompactlySupportedContinuousMap X ℝ) (E : ℕ → Set X) (c : ℕ → ℝ),
      (∀ n, 0 < c n) → (∀ n, Metric.ediam (E n) < ENNReal.ofReal δ) →
      (∀ x : X, ENNReal.ofReal (f x) ≤ ∑' n, if x ∈ E n then ENNReal.ofReal (c n) else 0) →
      pENN f ≤ ∑' n, ENNReal.ofReal (c n) * diamPow s (E n) := fun f E c hc hd hcov =>
    (iInf_le _ E).trans ((iInf_le _ c).trans ((iInf_le _ hc).trans ((iInf_le _ hd).trans (iInf_le _ hcov))))
  have hpENN_ne_top : ∀ f : CompactlySupportedContinuousMap X ℝ, pENN f ≠ ⊤ := by
    intro f
    have hbdd : ∃ M : ℝ, 0 < M ∧ ∀ x : X, f x ≤ M := by
      by_cases hX : Nonempty X
      · obtain ⟨x₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
        exact ⟨max 1 (f x₀), by positivity, fun x => (hmax (Set.mem_univ x)).trans (le_max_right _ _)⟩
      · rw [not_nonempty_iff] at hX
        exact ⟨1, by norm_num, fun x => (hX.false x).elim⟩
    obtain ⟨M, hM, hfM⟩ := hbdd
    have hM0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
    have hle : pENN f ≤ ENNReal.ofReal M * weightedHausdorffContent X δ s := by
      unfold weightedHausdorffContent
      rw [ENNReal.mul_iInf_of_ne hM0 ENNReal.ofReal_ne_top]
      refine le_iInf fun E => ?_
      rw [ENNReal.mul_iInf_of_ne hM0 ENNReal.ofReal_ne_top]
      refine le_iInf fun c => ?_
      rw [ENNReal.mul_iInf_of_ne hM0 ENNReal.ofReal_ne_top]
      refine le_iInf fun hc => ?_
      rw [ENNReal.mul_iInf_of_ne hM0 ENNReal.ofReal_ne_top]
      refine le_iInf fun hdiam => ?_
      rw [ENNReal.mul_iInf_of_ne hM0 ENNReal.ofReal_ne_top]
      refine le_iInf fun hcov => ?_
      refine (hpENN_le f E (fun n => M * c n) (fun n => mul_pos hM (hc n)) hdiam ?_).trans ?_
      · intro x
        calc ENNReal.ofReal (f x) ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (hfM x)
          _ = ENNReal.ofReal M * 1 := (mul_one _).symm
          _ ≤ ENNReal.ofReal M * ∑' n, if x ∈ E n then ENNReal.ofReal (c n) else 0 := by gcongr; exact hcov x
          _ = ∑' n, ENNReal.ofReal M * (if x ∈ E n then ENNReal.ofReal (c n) else 0) :=
              ENNReal.tsum_mul_left.symm
          _ = ∑' n, if x ∈ E n then ENNReal.ofReal (M * c n) else 0 := by
              congr 1; ext n; split_ifs
              · rw [ENNReal.ofReal_mul hM.le]
              · rw [mul_zero]
      · rw [ENNReal.tsum_mul_left.symm]
        refine le_of_eq (tsum_congr fun n => ?_)
        rw [ENNReal.ofReal_mul hM.le, mul_assoc]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (weightedHausdorffContent_ne_top_of_compact hδ hs)) hle
  let p : CompactlySupportedContinuousMap X ℝ → ℝ := fun f => (pENN f).toReal
  have hp_nonneg : ∀ f, 0 ≤ p f := fun _ => ENNReal.toReal_nonneg
  have hp_of_nonpos : ∀ f : CompactlySupportedContinuousMap X ℝ, (∀ x, f x ≤ 0) → p f = 0 := by
    intro f hf
    have h0 : pENN f = 0 := by
      apply le_antisymm _ bot_le
      refine (hpENN_le f (fun _ => ∅) (fun _ => 1) (fun _ => by norm_num)
        (fun _ => by rw [Metric.ediam_empty]; exact ENNReal.ofReal_pos.mpr hδ)
        (fun x => by rw [ENNReal.ofReal_eq_zero.mpr (hf x)]; exact bot_le)).trans ?_
      simp [diamPow_empty]
    simp [p, h0]
  have hpENN_smul_le : ∀ (t : ℝ), 0 < t → ∀ f : CompactlySupportedContinuousMap X ℝ,
      pENN (t • f) ≤ ENNReal.ofReal t * pENN f := by
    intro t ht f
    have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
    dsimp only [pENN]
    rw [ENNReal.mul_iInf_of_ne ht0 ENNReal.ofReal_ne_top]
    refine le_iInf fun E => ?_
    rw [ENNReal.mul_iInf_of_ne ht0 ENNReal.ofReal_ne_top]
    refine le_iInf fun c => ?_
    rw [ENNReal.mul_iInf_of_ne ht0 ENNReal.ofReal_ne_top]
    refine le_iInf fun hc => ?_
    rw [ENNReal.mul_iInf_of_ne ht0 ENNReal.ofReal_ne_top]
    refine le_iInf fun hdiam => ?_
    rw [ENNReal.mul_iInf_of_ne ht0 ENNReal.ofReal_ne_top]
    refine le_iInf fun hcov => ?_
    refine (hpENN_le (t • f) E (fun n => t * c n) (fun n => mul_pos ht (hc n)) hdiam ?_).trans ?_
    · intro x
      change ENNReal.ofReal (t * f x) ≤ _
      rw [ENNReal.ofReal_mul ht.le]
      calc ENNReal.ofReal t * ENNReal.ofReal (f x)
        _ ≤ ENNReal.ofReal t * ∑' n, if x ∈ E n then ENNReal.ofReal (c n) else 0 := by gcongr; exact hcov x
        _ = ∑' n, if x ∈ E n then ENNReal.ofReal (t * c n) else 0 := by
            rw [← ENNReal.tsum_mul_left]
            congr 1; ext n; split_ifs
            · rw [ENNReal.ofReal_mul ht.le]
            · rw [mul_zero]
    · rw [← ENNReal.tsum_mul_left]
      refine le_of_eq (tsum_congr fun n => ?_)
      rw [ENNReal.ofReal_mul ht.le, mul_assoc]
  have hp_hom : ∀ (t : ℝ), 0 < t → ∀ f : CompactlySupportedContinuousMap X ℝ, p (t • f) = t * p f := by
    intro t ht f
    have henn : pENN (t • f) = ENNReal.ofReal t * pENN f := by
      apply le_antisymm (hpENN_smul_le t ht f)
      have hback := hpENN_smul_le t⁻¹ (inv_pos.mpr ht) (t • f)
      rw [inv_smul_smul₀ ht.ne'] at hback
      calc ENNReal.ofReal t * pENN f
        _ ≤ ENNReal.ofReal t * (ENNReal.ofReal t⁻¹ * pENN (t • f)) := by gcongr
        _ = ENNReal.ofReal (t * t⁻¹) * pENN (t • f) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le]
        _ = pENN (t • f) := by rw [mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one, one_mul]
    simp only [p, henn, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le]
  have hp_add : ∀ f g : CompactlySupportedContinuousMap X ℝ, p (f + g) ≤ p f + p g := by
    intro f g
    have henn : pENN (f + g) ≤ pENN f + pENN g := by
      have hstep : ∀ (E₁ : ℕ → Set X) (c₁ : ℕ → ℝ) (hc₁ : ∀ n, 0 < c₁ n)
          (hd₁ : ∀ n, Metric.ediam (E₁ n) < ENNReal.ofReal δ)
          (hcov₁ : ∀ x, ENNReal.ofReal (f x) ≤ ∑' n, if x ∈ E₁ n then ENNReal.ofReal (c₁ n) else 0)
          (E₂ : ℕ → Set X) (c₂ : ℕ → ℝ) (hc₂ : ∀ n, 0 < c₂ n)
          (hd₂ : ∀ n, Metric.ediam (E₂ n) < ENNReal.ofReal δ)
          (hcov₂ : ∀ x, ENNReal.ofReal (g x) ≤ ∑' n, if x ∈ E₂ n then ENNReal.ofReal (c₂ n) else 0),
          pENN (f + g) ≤
            (∑' n, ENNReal.ofReal (c₁ n) * diamPow s (E₁ n)) +
            (∑' n, ENNReal.ofReal (c₂ n) * diamPow s (E₂ n)) := by
        intro E₁ c₁ hc₁ hd₁ hcov₁ E₂ c₂ hc₂ hd₂ hcov₂
        let E : ℕ → Set X := fun n => if n % 2 = 0 then E₁ (n / 2) else E₂ (n / 2)
        let c : ℕ → ℝ := fun n => if n % 2 = 0 then c₁ (n / 2) else c₂ (n / 2)
        have hc : ∀ n, 0 < c n := fun n => by dsimp only [c]; split_ifs; exact hc₁ _; exact hc₂ _
        have hd : ∀ n, Metric.ediam (E n) < ENNReal.ofReal δ := fun n => by
          dsimp only [E]; split_ifs; exact hd₁ _; exact hd₂ _
        have htsum_split : ∀ (u : ℕ → ENNReal),
            (∑' n, u n) = (∑' k, u (2 * k)) + (∑' k, u (2 * k + 1)) := fun u =>
          (tsum_even_add_odd (f := u) (CompleteLattice.summable (f := fun k => u (2 * k)))
            (CompleteLattice.summable (f := fun k => u (2 * k + 1)))).symm
        have hcov : ∀ x, ENNReal.ofReal ((f + g) x) ≤ ∑' n, if x ∈ E n then ENNReal.ofReal (c n) else 0 := by
          intro x
          change ENNReal.ofReal (f x + g x) ≤ _
          calc ENNReal.ofReal (f x + g x) ≤ ENNReal.ofReal (f x) + ENNReal.ofReal (g x) :=
                ENNReal.ofReal_add_le
            _ ≤ (∑' k, if x ∈ E₁ k then ENNReal.ofReal (c₁ k) else 0) +
                (∑' k, if x ∈ E₂ k then ENNReal.ofReal (c₂ k) else 0) := add_le_add (hcov₁ x) (hcov₂ x)
            _ = ∑' n, if x ∈ E n then ENNReal.ofReal (c n) else 0 := by
                rw [htsum_split (fun n => if x ∈ E n then ENNReal.ofReal (c n) else 0)]
                congr 1
                · refine tsum_congr fun k => ?_
                  simp [E, c]
                · refine tsum_congr fun k => ?_
                  have hdiv : (2 * k + 1) / 2 = k := by omega
                  simp [E, c, hdiv]
        refine (hpENN_le (f + g) E c hc hd hcov).trans ?_
        rw [htsum_split (fun n => ENNReal.ofReal (c n) * diamPow s (E n))]
        apply le_of_eq
        congr 1
        · refine tsum_congr fun k => ?_
          simp [E, c]
        · refine tsum_congr fun k => ?_
          have hdiv : (2 * k + 1) / 2 = k := by omega
          simp [E, c, hdiv]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hf_lt : pENN f < pENN f + (ε : ENNReal) / 2 :=
        ENNReal.lt_add_right (hpENN_ne_top f) (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)).ne'
      have hg_lt : pENN g < pENN g + (ε : ENNReal) / 2 :=
        ENNReal.lt_add_right (hpENN_ne_top g) (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)).ne'
      obtain ⟨E₁, hf1⟩ := iInf_lt_iff.mp hf_lt
      obtain ⟨c₁, hf2⟩ := iInf_lt_iff.mp hf1
      obtain ⟨hc₁, hf3⟩ := iInf_lt_iff.mp hf2
      obtain ⟨hd₁, hf4⟩ := iInf_lt_iff.mp hf3
      obtain ⟨hcov₁, h1⟩ := iInf_lt_iff.mp hf4
      obtain ⟨E₂, hg1⟩ := iInf_lt_iff.mp hg_lt
      obtain ⟨c₂, hg2⟩ := iInf_lt_iff.mp hg1
      obtain ⟨hc₂, hg3⟩ := iInf_lt_iff.mp hg2
      obtain ⟨hd₂, hg4⟩ := iInf_lt_iff.mp hg3
      obtain ⟨hcov₂, h2⟩ := iInf_lt_iff.mp hg4
      calc pENN (f + g) ≤ (∑' n, ENNReal.ofReal (c₁ n) * diamPow s (E₁ n)) +
              (∑' n, ENNReal.ofReal (c₂ n) * diamPow s (E₂ n)) :=
            hstep E₁ c₁ hc₁ hd₁ hcov₁ E₂ c₂ hc₂ hd₂ hcov₂
        _ ≤ (pENN f + (ε : ENNReal) / 2) + (pENN g + (ε : ENNReal) / 2) := add_le_add h1.le h2.le
        _ = pENN f + pENN g + ((ε : ENNReal) / 2 + (ε : ENNReal) / 2) := by ring
        _ = pENN f + pENN g + (ε : ENNReal) := by rw [ENNReal.add_halves]
    dsimp only [p]
    rw [← ENNReal.toReal_add (hpENN_ne_top f) (hpENN_ne_top g)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hpENN_ne_top f, hpENN_ne_top g⟩) henn
  let oneCc : CompactlySupportedContinuousMap X ℝ :=
    ⟨ContinuousMap.const X (1 : ℝ), HasCompactSupport.of_compactSpace _⟩
  have hpENN_one : pENN oneCc = weightedHausdorffContent X δ s := by
    simp [pENN, oneCc, weightedHausdorffContent]
  let S₀ : Submodule ℝ (CompactlySupportedContinuousMap X ℝ) := Submodule.span ℝ {oneCc}
  have hex_L : ∃ L : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ,
      L oneCc = p oneCc ∧ ∀ f, L f ≤ p f := by
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      let f₀ : S₀ →ₗ[ℝ] ℝ :=
        { toFun := fun v => v.1 x₀ * p oneCc
          map_add' := fun u v => by change (u.1 x₀ + v.1 x₀) * p oneCc = _; ring
          map_smul' := fun r u => by change (r * u.1 x₀) * p oneCc = r * (u.1 x₀ * p oneCc); ring }
      have hf₀_le : ∀ v : S₀, f₀ v ≤ p v.1 := by
        intro v
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp v.2
        have hvx : v.1 x₀ = r := by rw [← hr]; change r * (1 : ℝ) = r; ring
        change v.1 x₀ * p oneCc ≤ p v.1
        rw [hvx, ← hr]
        rcases lt_trichotomy r 0 with hr_lt | hr0 | hr_gt
        · have hnp : ∀ x : X, (r • oneCc) x ≤ 0 := fun x => by
            change r * (1 : ℝ) ≤ 0; linarith
          rw [hp_of_nonpos _ hnp]
          exact mul_nonpos_of_nonpos_of_nonneg hr_lt.le (hp_nonneg oneCc)
        · rw [hr0, zero_smul, zero_mul, hp_of_nonpos 0 (fun _ => le_refl 0)]
        · rw [hp_hom r hr_gt oneCc]
      obtain ⟨L, hL_ext, hL_le⟩ :=
        exists_extension_of_le_sublinear ⟨S₀, f₀⟩ p hp_hom hp_add hf₀_le
      have hL1 : L oneCc = p oneCc := by
        have hmem : oneCc ∈ S₀ := Submodule.subset_span (Set.mem_singleton oneCc)
        have h := hL_ext ⟨oneCc, hmem⟩
        change L oneCc = (1 : ℝ) * p oneCc at h
        rwa [one_mul] at h
      exact ⟨L, hL1, hL_le⟩
    · rw [not_nonempty_iff] at hX
      have h0 : p oneCc = 0 := hp_of_nonpos oneCc (fun x => (hX.false x).elim)
      exact ⟨0, by simp [h0], fun f => hp_nonneg f⟩
  obtain ⟨L, hL1, hL_le⟩ := hex_L
  have hL_pos : ∀ f : CompactlySupportedContinuousMap X ℝ, 0 ≤ f → 0 ≤ L f := by
    intro f hf
    have hneg : ∀ x : X, (-f) x ≤ 0 := fun x => by
      have hx : (0 : ℝ) ≤ f x := hf x
      change -(f x) ≤ 0; linarith
    have hle := hL_le (-f)
    rw [map_neg, hp_of_nonpos (-f) hneg] at hle
    linarith
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ L hL_pos
  let μ : Measure X := RealRMK.rieszMeasure Λ
  have hμ_fin : IsFiniteMeasure μ := by
    constructor
    exact isCompact_univ.measure_lt_top
  refine ⟨μ, ?_, ?_⟩
  · have hint := RealRMK.integral_rieszMeasure Λ oneCc
    have hint_eq : ∫ x : X, oneCc x ∂μ = μ.real Set.univ := by
      simp [oneCc]
    have hreal : μ.real Set.univ = (weightedHausdorffContent X δ s).toReal := by
      rw [← hint_eq, hint]
      change L oneCc = _
      rw [hL1]
      simp [p, hpENN_one]
    have hμ_nt : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    have hw_nt : weightedHausdorffContent X δ s ≠ ⊤ := weightedHausdorffContent_ne_top_of_compact hδ hs
    rw [← ENNReal.ofReal_toReal hμ_nt, ← ENNReal.ofReal_toReal hw_nt]
    exact congrArg ENNReal.ofReal hreal
  · intro E hEdiam
    by_cases hE : E.Nonempty
    · let K : Set X := closure E
      have hK_ne : K.Nonempty := hE.closure
      have hK_closed : IsClosed K := isClosed_closure
      have hK_diam : Metric.ediam K = Metric.ediam E := Metric.ediam_closure E
      have hK_lt : Metric.ediam K < ENNReal.ofReal δ := hK_diam ▸ hEdiam
      have hK_nt : Metric.ediam K ≠ ⊤ := ne_top_of_lt hK_lt
      set dK : ℝ := (Metric.ediam K).toReal
      have hdK_nn : 0 ≤ dK := ENNReal.toReal_nonneg
      have hdK_lt : dK < δ := by
        have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hK_lt
        rwa [ENNReal.toReal_ofReal hδ.le] at this
      have hμK_le : ∀ η : ℝ, 0 < η → dK + 2 * η < δ →
          μ K ≤ ENNReal.ofReal ((dK + 2 * η) ^ s) := by
        intro η hη hηδ
        let U : Set X := {x : X | Metric.infDist x K < η}
        have hK_sub_U : K ⊆ U := fun x hx => by
          show Metric.infDist x K < η
          rw [Metric.infDist_zero_of_mem hx]; exact hη
        have hU_diam : Metric.ediam U ≤ ENNReal.ofReal (dK + 2 * η) := by
          refine Metric.ediam_le fun x hx y hy => ?_
          rw [edist_dist]
          apply ENNReal.ofReal_le_ofReal
          have hx' : Metric.infDist x K < η := hx
          have hy' : Metric.infDist y K < η := hy
          obtain ⟨kx, hkx, hdkx⟩ := (Metric.infDist_lt_iff hK_ne).mp hx'
          obtain ⟨ky, hky, hdky⟩ := (Metric.infDist_lt_iff hK_ne).mp hy'
          have hdk : dist kx ky ≤ dK := by
            have hle := Metric.edist_le_ediam_of_mem hkx hky
            rw [edist_dist] at hle
            have := ENNReal.toReal_mono hK_nt hle
            rwa [ENNReal.toReal_ofReal dist_nonneg] at this
          calc dist x y ≤ dist x kx + dist kx y := dist_triangle x kx y
            _ ≤ dist x kx + (dist kx ky + dist ky y) := by linarith [dist_triangle kx ky y]
            _ = dist x kx + (dist kx ky + dist y ky) := by rw [dist_comm ky y]
            _ ≤ η + (dK + η) := by linarith
            _ = dK + 2 * η := by ring
        have hU_diam_lt : Metric.ediam U < ENNReal.ofReal δ :=
          hU_diam.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hηδ)
        let fη_cont : C(X, ℝ) :=
          ⟨fun x => max 0 (1 - Metric.infDist x K / η),
            continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt K).div_const η))⟩
        let fη : CompactlySupportedContinuousMap X ℝ :=
          ⟨fη_cont, HasCompactSupport.of_compactSpace _⟩
        have hfη_nn : ∀ x, 0 ≤ fη x := fun x => le_max_left 0 _
        have hfη_le1 : ∀ x, fη x ≤ 1 := fun x =>
          max_le zero_le_one (sub_le_self 1 (div_nonneg (Metric.infDist_nonneg (x := x) (s := K)) hη.le))
        have hfη_K : ∀ x ∈ K, fη x = 1 := fun x hx => by
          change max 0 (1 - Metric.infDist x K / η) = 1
          rw [Metric.infDist_zero_of_mem hx, zero_div, sub_zero, max_eq_right (by norm_num)]
        have hfη_out : ∀ x, x ∉ U → fη x = 0 := fun x hx => by
          change max 0 (1 - Metric.infDist x K / η) = 0
          have hge : η ≤ Metric.infDist x K := not_lt.mp hx
          have h1 : 1 ≤ Metric.infDist x K / η := (one_le_div hη).mpr hge
          rw [max_eq_left (by linarith)]
        have hp_fη : pENN fη ≤ diamPow s U := by
          let Eseq : ℕ → Set X := fun n => if n = 0 then U else ∅
          have hcov : ∀ x : X, ENNReal.ofReal (fη x) ≤
              ∑' n, if x ∈ Eseq n then ENNReal.ofReal (1 : ℝ) else 0 := by
            intro x
            by_cases hxU : x ∈ U
            · calc ENNReal.ofReal (fη x) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hfη_le1 x)
                _ = if x ∈ Eseq 0 then ENNReal.ofReal (1 : ℝ) else 0 := by simp [Eseq, hxU]
                _ ≤ ∑' n, if x ∈ Eseq n then ENNReal.ofReal (1 : ℝ) else 0 :=
                    le_tsum (fun n => if x ∈ Eseq n then ENNReal.ofReal (1 : ℝ) else 0) 0
            · rw [hfη_out x hxU, ENNReal.ofReal_zero]; exact bot_le
          have hEseq_diam : ∀ n, Metric.ediam (Eseq n) < ENNReal.ofReal δ := by
            intro n; dsimp only [Eseq]; split_ifs
            · exact hU_diam_lt
            · rw [Metric.ediam_empty]; exact ENNReal.ofReal_pos.mpr hδ
          refine (hpENN_le fη Eseq (fun _ => 1) (fun _ => by norm_num) hEseq_diam hcov).trans ?_
          rw [tsum_eq_single 0 (fun n hn => by simp [Eseq, hn, diamPow_empty])]
          simp [Eseq]
        have hμK_real : μ.real K ≤ Λ fη := by
          rw [← RealRMK.integral_rieszMeasure Λ fη]
          have hind : μ.real K = ∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂μ := by
            rw [integral_indicator hK_closed.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
          rw [hind]
          refine integral_mono_of_nonneg (ae_of_all μ fun x => Set.indicator_nonneg (fun _ _ => by norm_num) x)
            (fη.continuous.integrable_of_hasCompactSupport fη.hasCompactSupport) (ae_of_all μ fun x => ?_)
          by_cases hxK : x ∈ K
          · simp [Set.indicator_of_mem hxK, hfη_K x hxK]
          · simp [Set.indicator_of_notMem hxK, hfη_nn x]
        have hΛ_le : Λ fη ≤ (dK + 2 * η) ^ s := by
          have h1 : Λ fη ≤ p fη := hL_le fη
          have h2 : p fη ≤ (ENNReal.ofReal ((dK + 2 * η) ^ s)).toReal := by
            dsimp only [p]
            apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
            refine hp_fη.trans ?_
            refine (diamPow_le_of_ediam_le hs hU_diam).trans ?_
            rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) hs]
          rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) s)] at h2
          exact h1.trans h2
        have hμK_nt : μ K ≠ ⊤ := measure_ne_top μ K
        rw [← ENNReal.ofReal_toReal hμK_nt]
        exact ENNReal.ofReal_le_ofReal (hμK_real.trans hΛ_le)
      have hμK_diam : μ K ≤ diamPow s K := by
        have hKne : K ≠ ∅ := Set.nonempty_iff_ne_empty.mp hK_ne
        simp only [diamPow, hKne, ↓reduceIte]
        have hK_eq : (Metric.ediam K) ^ s = ENNReal.ofReal (dK ^ s) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg hdK_nn hs, ENNReal.ofReal_toReal hK_nt]
        rw [hK_eq]
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · have h := hμK_le ((δ - dK) / 4) (by linarith) (by linarith)
          simpa using h
        · have hμK_nt : μ K ≠ ⊤ := measure_ne_top μ K
          rw [← ENNReal.ofReal_toReal hμK_nt]
          apply ENNReal.ofReal_le_ofReal
          by_contra hlt
          push Not at hlt
          have hcont : ContinuousAt (fun u : ℝ => u ^ s) dK :=
            Real.continuousAt_rpow_const dK s (Or.inr hs_pos.le)
          have hev := hcont.eventually (Iio_mem_nhds hlt)
          rw [Metric.eventually_nhds_iff] at hev
          obtain ⟨r₀, hr₀, hball⟩ := hev
          let η : ℝ := min ((δ - dK) / 4) (r₀ / 4)
          have hη : 0 < η := lt_min (by linarith) (by linarith)
          have hηδ : dK + 2 * η < δ := by
            have : η ≤ (δ - dK) / 4 := min_le_left _ _
            linarith
          have hdist : dist (dK + 2 * η) dK < r₀ := by
            rw [Real.dist_eq, show dK + 2 * η - dK = 2 * η by ring, abs_of_pos (by linarith)]
            have : η ≤ r₀ / 4 := min_le_right _ _
            linarith
          have hlt2 : (dK + 2 * η) ^ s < (μ K).toReal := hball hdist
          have hle2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hμK_le η hη hηδ)
          rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) s)] at hle2
          linarith
      calc μ E ≤ μ K := measure_mono subset_closure
        _ ≤ diamPow s K := hμK_diam
        _ = diamPow s E := by
            have hEne : E ≠ ∅ := Set.nonempty_iff_ne_empty.mp hE
            have hKne : K ≠ ∅ := Set.nonempty_iff_ne_empty.mp hK_ne
            simp [diamPow, hEne, hKne, hK_diam]
    · rw [Set.not_nonempty_iff_eq_empty] at hE
      simp [hE, diamPow_empty]

-- ============================================================================
-- Claim 10: Corollary 4.4 (Quantitative Frostman's lemma)
-- ============================================================================

def claim_10 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
        [MeasurableSpace X] [BorelSpace X] (δ : ℝ),
        0 < δ → δ ≤ δ₀ →
        ∃ (μ : Measure X), IsProbabilityMeasure μ ∧
          ∀ E : Set X, Metric.ediam E < ENNReal.ofReal (δ / 6) →
            μ E ≤ diamPow (c * hausdorffDimScale X δ) E

private lemma hausdorffContent_antitone_s {X : Type*} [MetricSpace X]
    {δ s t : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) (hs : 0 ≤ s) (hst : s ≤ t) :
    hausdorffContent X δ t ≤ (ENNReal.ofReal δ) ^ (t - s) * hausdorffContent X δ s := by
  have hδ_pos : (0 : ENNReal) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ0
  have hpow_ne0 : (ENNReal.ofReal δ) ^ (t - s) ≠ 0 :=
    (ENNReal.rpow_pos hδ_pos ENNReal.ofReal_ne_top).ne'
  have hpow_nt : (ENNReal.ofReal δ) ^ (t - s) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hst) ENNReal.ofReal_ne_top
  unfold hausdorffContent
  rw [ENNReal.mul_iInf_of_ne hpow_ne0 hpow_nt]
  refine le_iInf fun E => ?_
  rw [ENNReal.mul_iInf_of_ne hpow_ne0 hpow_nt]
  refine le_iInf fun hcov => ?_
  rw [ENNReal.mul_iInf_of_ne hpow_ne0 hpow_nt]
  refine le_iInf fun hdiam => ?_
  refine (hausdorffContent_le E hcov hdiam).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  unfold diamPow
  split_ifs with hE
  · simp
  · have hd : Metric.ediam (E n) ≤ ENNReal.ofReal δ := (hdiam n).le
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    calc (Metric.ediam (E n)) ^ t
      _ = (Metric.ediam (E n)) ^ ((t - s) + s) := by ring_nf
      _ = (Metric.ediam (E n)) ^ (t - s) * (Metric.ediam (E n)) ^ s := by
          rcases eq_or_lt_of_le (zero_le (a := Metric.ediam (E n))) with h0 | hpos
          · rw [← h0]
            rcases eq_or_lt_of_le hts with hts0 | hts_pos
            · have heq : t = s := by linarith
              subst heq; simp
            · have ht_pos : 0 < t - s + s := by linarith
              rw [ENNReal.zero_rpow_of_pos ht_pos, ENNReal.zero_rpow_of_pos hts_pos, zero_mul]
          · exact ENNReal.rpow_add _ _ hpos.ne' (ne_top_of_lt (hdiam n))
      _ ≤ (ENNReal.ofReal δ) ^ (t - s) * (Metric.ediam (E n)) ^ s := by
          gcongr

theorem prove_claim_10 : claim_10 := by
  intro c hc0 hc1
  let exp_val : ℝ := (2 * c) / (1 - c)
  have hexp_pos : 0 < exp_val := div_pos (by linarith) (by linarith)
  let δ₀ : ℝ := (1 / 6 : ℝ) ^ exp_val
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hδ₀_lt1 : δ₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, ?_⟩
  intro X _ _ hne _ _ δ hδ0 hδ_le
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ_le hδ₀_lt1
  set D : ℝ := hausdorffDimScale X δ
  have hS_zero : (1 : ENNReal) ≤ hausdorffContent X δ 0 := by
    refine le_iInf fun E => le_iInf fun hcov => le_iInf fun _ => ?_
    obtain ⟨x₀⟩ := hne
    have hx₀ : x₀ ∈ ⋃ n, E n := by rw [hcov]; trivial
    obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hx₀
    have hne0 : E n₀ ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x₀, hn₀⟩
    calc (1 : ENNReal) = diamPow 0 (E n₀) := by simp [diamPow, hne0]
      _ ≤ ∑' n, diamPow 0 (E n) := le_tsum (fun n => diamPow 0 (E n)) n₀
  have hS_ne : {u : ℝ | 0 ≤ u ∧ (1 : ENNReal) ≤ hausdorffContent X δ u}.Nonempty :=
    ⟨0, le_refl 0, hS_zero⟩
  have hS_bdd : BddAbove {u : ℝ | 0 ≤ u ∧ (1 : ENNReal) ≤ hausdorffContent X δ u} := by
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
      (fun x : X => Metric.ball x (δ / 3)) (fun x => Metric.isOpen_ball)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
    refine ⟨max 1 (Real.logb (1 / δ) (F.card + 1)), fun u ⟨hu0, hu1⟩ => ?_⟩
    have hcov_le : hausdorffContent X δ u ≤ (F.card : ENNReal) * (ENNReal.ofReal δ) ^ u := by
      have h1 := hausdorffContent_le_finset (s := u) hδ0 F (fun x => Metric.ball x (δ / 3)) hF
        (fun x _ => (ediam_ball_le x (by positivity)).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff hδ0).mpr (by linarith)))
      refine h1.trans ?_
      calc ∑ x ∈ F, diamPow u (Metric.ball x (δ / 3))
        _ ≤ ∑ _x ∈ F, (ENNReal.ofReal δ) ^ u := Finset.sum_le_sum fun x _ =>
            diamPow_le_of_ediam_le hu0
              ((ediam_ball_le x (by positivity)).trans
                (ENNReal.ofReal_le_ofReal (by linarith)))
        _ = (F.card : ENNReal) * (ENNReal.ofReal δ) ^ u := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1_le : (1 : ENNReal) ≤ (F.card : ENNReal) * (ENNReal.ofReal δ) ^ u := hu1.trans hcov_le
    by_contra hgt
    push Not at hgt
    have hgt2 : Real.logb (1 / δ) (F.card + 1) < u := lt_of_le_of_lt (le_max_right _ _) hgt
    have hinv_gt1 : 1 < 1 / δ := (one_lt_div hδ0).mpr hδ1
    have hpow_gt : ((F.card : ℝ) + 1) < (1 / δ) ^ u := by
      have h1 := Real.rpow_lt_rpow_of_exponent_lt hinv_gt1 hgt2
      rwa [Real.rpow_logb (by positivity) hinv_gt1.ne' (by positivity)] at h1
    have hmul_lt1 : (F.card : ℝ) * δ ^ u < 1 := by
      have hδu : δ ^ u = ((1 / δ) ^ u)⁻¹ := by
        rw [one_div, Real.inv_rpow hδ0.le, inv_inv]
      rw [hδu, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos (by positivity) _), one_mul]
      linarith
    have hle_r := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top F.card)
        (ENNReal.rpow_ne_top_of_nonneg hu0 ENNReal.ofReal_ne_top)) h1_le
    rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.ofReal_rpow_of_nonneg hδ0.le hu0,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hδ0.le u)] at hle_r
    linarith
  have hD_nn : 0 ≤ D := le_csSup hS_bdd ⟨le_refl 0, hS_zero⟩
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · obtain ⟨x₀⟩ := hne
    refine ⟨Measure.dirac x₀, inferInstance, fun E _ => ?_⟩
    rw [← hD0, mul_zero]
    by_cases hE : E = ∅
    · simp [hE, diamPow_empty]
    · simp only [diamPow, hE, ↓reduceIte, ENNReal.rpow_zero]
      exact prob_le_one
  · set s : ℝ := c * D
    set t : ℝ := ((1 + c) / 2) * D
    have hs_pos : 0 < s := mul_pos hc0 hD_pos
    have hst : s < t := by dsimp only [s, t]; nlinarith
    have htD : t < D := by dsimp only [t]; nlinarith
    obtain ⟨u, ⟨hu0, hu1⟩, htu⟩ := exists_lt_of_lt_csSup hS_ne htD
    have hsu : s ≤ u := le_of_lt (hst.trans htu)
    have hH_ge : (6 : ENNReal) ^ s ≤ hausdorffContent X δ s := by
      have h1 := hausdorffContent_antitone_s (X := X) hδ0 hδ1.le hs_pos.le hsu
      have h2 : (1 : ENNReal) ≤ (ENNReal.ofReal δ) ^ (u - s) * hausdorffContent X δ s := hu1.trans h1
      have hδ_pow_le : (ENNReal.ofReal δ) ^ (u - s) ≤ (ENNReal.ofReal δ) ^ (t - s) :=
        ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.mpr hδ1.le) (by linarith)
      have h3 : (1 : ENNReal) ≤ (ENNReal.ofReal δ) ^ (t - s) * hausdorffContent X δ s := by
        calc (1 : ENNReal) ≤ (ENNReal.ofReal δ) ^ (u - s) * hausdorffContent X δ s := h2
          _ ≤ (ENNReal.ofReal δ) ^ (t - s) * hausdorffContent X δ s := by gcongr
      have hδts_le : (ENNReal.ofReal δ) ^ (t - s) ≤ ((6 : ENNReal) ^ s)⁻¹ := by
        have hts_eq : t - s = ((1 - c) / (2 * c)) * s := by
          dsimp only [s, t]; field_simp [hc0.ne']; ring
        rw [hts_eq, ← ENNReal.rpow_neg]
        have hbase : (ENNReal.ofReal δ) ^ ((1 - c) / (2 * c)) ≤ (6 : ENNReal)⁻¹ := by
          have hle1 : (ENNReal.ofReal δ) ^ ((1 - c) / (2 * c)) ≤ (ENNReal.ofReal δ₀) ^ ((1 - c) / (2 * c)) :=
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hδ_le) (by positivity)
          refine hle1.trans (le_of_eq ?_)
          rw [ENNReal.ofReal_rpow_of_nonneg hδ₀_pos.le (by positivity)]
          have hr : δ₀ ^ ((1 - c) / (2 * c)) = 1 / 6 := by
            dsimp only [δ₀, exp_val]
            rw [← Real.rpow_mul (by norm_num)]
            have hprod : 2 * c / (1 - c) * ((1 - c) / (2 * c)) = 1 := by
              field_simp [hc0.ne', (sub_pos.mpr hc1).ne']
            rw [hprod, Real.rpow_one]
          rw [hr, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
        calc (ENNReal.ofReal δ) ^ (((1 - c) / (2 * c)) * s)
          _ = ((ENNReal.ofReal δ) ^ ((1 - c) / (2 * c))) ^ s := ENNReal.rpow_mul _ _ _
          _ ≤ ((6 : ENNReal)⁻¹) ^ s := ENNReal.rpow_le_rpow hbase hs_pos.le
          _ = (6 : ENNReal) ^ (-s) := by rw [ENNReal.inv_rpow, ENNReal.rpow_neg]
      have h4 : (1 : ENNReal) ≤ ((6 : ENNReal) ^ s)⁻¹ * hausdorffContent X δ s := by
        calc (1 : ENNReal) ≤ (ENNReal.ofReal δ) ^ (t - s) * hausdorffContent X δ s := h3
          _ ≤ ((6 : ENNReal) ^ s)⁻¹ * hausdorffContent X δ s := by gcongr
      have h6pos : (6 : ENNReal) ^ s ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
      have h6top : (6 : ENNReal) ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs_pos.le (by norm_num)
      have h5 : (6 : ENNReal) ^ s * 1 ≤ (6 : ENNReal) ^ s * (((6 : ENNReal) ^ s)⁻¹ * hausdorffContent X δ s) := by
        gcongr
      rwa [mul_one, ← mul_assoc, ENNReal.mul_inv_cancel h6pos h6top, one_mul] at h5
    have h8 := prove_claim_8 (X := X) (δ / 6) s (by positivity) hs_pos.le
    rw [show 6 * (δ / 6) = δ by ring] at h8
    have hlam_ge1 : (1 : ENNReal) ≤ weightedHausdorffContent X (δ / 6) s := by
      have hle := hH_ge.trans h8
      have h6pos : (6 : ENNReal) ^ s ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
      have h6top : (6 : ENNReal) ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs_pos.le (by norm_num)
      have hmul : ((6 : ENNReal) ^ s)⁻¹ * (6 : ENNReal) ^ s ≤
          ((6 : ENNReal) ^ s)⁻¹ * ((6 : ENNReal) ^ s * weightedHausdorffContent X (δ / 6) s) := by gcongr
      rwa [ENNReal.inv_mul_cancel h6pos h6top, ← mul_assoc,
           ENNReal.inv_mul_cancel h6pos h6top, one_mul] at hmul
    obtain ⟨μ₀, hμ₀_univ, hμ₀_bound⟩ := prove_claim_9 (X := X) (δ / 6) s (by positivity) hs_pos.le
    have hμ₀_nt : μ₀ Set.univ ≠ ⊤ := by
      rw [hμ₀_univ]; exact weightedHausdorffContent_ne_top_of_compact (by positivity) hs_pos.le
    have hμ₀_ge1 : (1 : ENNReal) ≤ μ₀ Set.univ := hμ₀_univ ▸ hlam_ge1
    have hμ₀_ne0 : μ₀ Set.univ ≠ 0 := (lt_of_lt_of_le zero_lt_one hμ₀_ge1).ne'
    let μ : Measure X := (μ₀ Set.univ)⁻¹ • μ₀
    refine ⟨μ, ⟨?_⟩, ?_⟩
    · simp [μ, ENNReal.inv_mul_cancel hμ₀_ne0 hμ₀_nt]
    · intro E hE
      have hinv_le1 : (μ₀ Set.univ)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hμ₀_ge1
      calc μ E = (μ₀ Set.univ)⁻¹ * μ₀ E := rfl
        _ ≤ 1 * diamPow s E := mul_le_mul' hinv_le1 (hμ₀_bound E hE)
        _ = diamPow s E := one_mul _

-- ============================================================================
-- Claim 11: Lemma 4.10 (Optimal transport / diagonal couplings on finite sets)
-- ============================================================================

def claim_11 : Prop :=
  ∀ {A : Type} [Fintype A] (μ_seq : ℕ → A → ℝ) (μ : A → ℝ),
    (∀ n a, 0 ≤ μ_seq n a) → (∀ n, ∑ a, μ_seq n a = 1) →
    (∀ a, 0 ≤ μ a) → (∑ a, μ a = 1) →
    (∀ a, Tendsto (fun n => μ_seq n a) atTop (nhds (μ a))) →
    ∃ π_seq : ℕ → A × A → ℝ,
      (∀ n p, 0 ≤ π_seq n p) ∧
      (∀ n, ∑ p, π_seq n p = 1) ∧
      (∀ n a, ∑ b, π_seq n (a, b) = μ_seq n a) ∧
      (∀ n b, ∑ a, π_seq n (a, b) = μ b) ∧
      (∀ a b, Tendsto (fun n => π_seq n (a, b)) atTop (nhds (if a = b then μ a else 0)))

theorem prove_claim_11 : claim_11 := by
  intro A _ μ_seq μ hμn_nn hμn_sum hμ_nn hμ_sum hconv
  let m : ℕ → A → ℝ := fun n a => min (μ_seq n a) (μ a)
  let c : ℕ → ℝ := fun n => ∑ a : A, (μ_seq n a - m n a)
  have hm_le_n : ∀ n a, m n a ≤ μ_seq n a := fun n a => min_le_left _ _
  have hm_le : ∀ n a, m n a ≤ μ a := fun n a => min_le_right _ _
  have hm_nn : ∀ n a, 0 ≤ m n a := fun n a => le_min (hμn_nn n a) (hμ_nn a)
  have hc_eq : ∀ n, c n = ∑ a : A, (μ a - m n a) := by
    intro n
    dsimp only [c]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hμn_sum n, hμ_sum]
  have hc_nn : ∀ n, 0 ≤ c n := fun n => Finset.sum_nonneg fun a _ => sub_nonneg.mpr (hm_le_n n a)
  let π_seq : ℕ → A × A → ℝ := fun n p =>
    (if p.1 = p.2 then m n p.1 else 0) +
      if c n = 0 then 0 else (μ_seq n p.1 - m n p.1) * (μ p.2 - m n p.2) / c n
  have hπ_nn : ∀ n p, 0 ≤ π_seq n p := by
    intro n p
    dsimp only [π_seq]
    apply add_nonneg
    · split_ifs; exact hm_nn n p.1; exact le_refl 0
    · split_ifs
      · exact le_refl 0
      · exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hm_le_n n p.1)) (sub_nonneg.mpr (hm_le n p.2))) (hc_nn n)
  have hmarg1 : ∀ n a, ∑ b : A, π_seq n (a, b) = μ_seq n a := by
    intro n a
    dsimp only [π_seq]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ b : A, (if a = b then m n a else 0) = m n a := by simp
    rw [h1]
    by_cases hc0 : c n = 0
    · simp only [hc0, ↓reduceIte, Finset.sum_const_zero, add_zero]
      have hterm0 : μ_seq n a - m n a = 0 := by
        have hle := Finset.single_le_sum (f := fun x => μ_seq n x - m n x)
          (fun x _ => sub_nonneg.mpr (hm_le_n n x)) (Finset.mem_univ a)
        linarith [sub_nonneg.mpr (hm_le_n n a)]
      linarith
    · simp only [hc0, ↓reduceIte]
      have h2 : ∑ b : A, (μ_seq n a - m n a) * (μ b - m n b) / c n =
          (μ_seq n a - m n a) * (∑ b : A, (μ b - m n b)) / c n := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
      rw [h2, ← hc_eq n, mul_div_cancel_right₀ _ hc0]
      ring
  have hmarg2 : ∀ n b, ∑ a : A, π_seq n (a, b) = μ b := by
    intro n b
    dsimp only [π_seq]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ a : A, (if a = b then m n a else 0) = m n b := by simp
    rw [h1]
    by_cases hc0 : c n = 0
    · simp only [hc0, ↓reduceIte, Finset.sum_const_zero, add_zero]
      have hterm0 : μ b - m n b = 0 := by
        have hle := Finset.single_le_sum (f := fun x => μ x - m n x)
          (fun x _ => sub_nonneg.mpr (hm_le n x)) (Finset.mem_univ b)
        have hce : ∑ x : A, (μ x - m n x) = 0 := by rw [← hc_eq n, hc0]
        linarith [sub_nonneg.mpr (hm_le n b)]
      linarith
    · simp only [hc0, ↓reduceIte]
      have h2 : ∑ a : A, (μ_seq n a - m n a) * (μ b - m n b) / c n =
          (∑ a : A, (μ_seq n a - m n a)) * (μ b - m n b) / c n := by
        rw [← Finset.sum_div, ← Finset.sum_mul]
      rw [h2]
      change m n b + c n * (μ b - m n b) / c n = μ b
      rw [mul_div_cancel_left₀ _ hc0]
      ring
  refine ⟨π_seq, hπ_nn, ?_, hmarg1, hmarg2, ?_⟩
  · intro n
    rw [Fintype.sum_prod_type]
    simp_rw [hmarg1 n]
    exact hμn_sum n
  · intro a b
    have hm_conv : Tendsto (fun n => m n a) atTop (nhds (μ a)) := by
      have h := (hconv a).min (tendsto_const_nhds (x := μ a))
      simpa [m] using h
    have hrem_conv : Tendsto (fun n => if c n = 0 then 0 else (μ_seq n a - m n a) * (μ b - m n b) / c n)
        atTop (nhds 0) := by
      have hdiff_conv : Tendsto (fun n => μ_seq n a - m n a) atTop (nhds 0) := by
        simpa using (hconv a).sub hm_conv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_conv ?_ ?_
      · intro n
        dsimp only
        split_ifs
        · exact le_refl 0
        · exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hm_le_n n a)) (sub_nonneg.mpr (hm_le n b))) (hc_nn n)
      · intro n
        dsimp only
        split_ifs with hc0
        · exact sub_nonneg.mpr (hm_le_n n a)
        · have hbc : μ b - m n b ≤ c n := by
            rw [hc_eq n]
            exact Finset.single_le_sum (f := fun x => μ x - m n x)
              (fun x _ => sub_nonneg.mpr (hm_le n x)) (Finset.mem_univ b)
          have hc_pos : 0 < c n := lt_of_le_of_ne (hc_nn n) (Ne.symm hc0)
          rw [div_le_iff₀ hc_pos]
          exact mul_le_mul_of_nonneg_left hbc (sub_nonneg.mpr (hm_le_n n a))
    have hdiag_conv : Tendsto (fun n => if a = b then m n a else 0) atTop (nhds (if a = b then μ a else 0)) := by
      split_ifs
      · exact hm_conv
      · exact tendsto_const_nhds
    simpa [π_seq] using hdiag_conv.add hrem_conv

end Audit.A3069
