import Mathlib

set_option autoImplicit false

namespace Audit.A2945

open MeasureTheory Filter Topology Set

abbrev UnitI : Type := Set.Icc (0 : ℝ) 1

noncomputable def μ01 : Measure UnitI :=
  Measure.comap Subtype.val (volume : Measure ℝ)

lemma map_val_μ01 : Measure.map Subtype.val μ01 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs, μ01,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun t ht => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr ht)
        _ (measurable_subtype_coe hs),
      Measure.restrict_apply hs]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨y, hy⟩, h1, rfl⟩; exact ⟨h1, hy⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩

instance instIsProbabilityMeasureμ01 : IsProbabilityMeasure μ01 := by
  constructor
  have h1 : (Measure.map Subtype.val μ01) Set.univ = μ01 Set.univ := by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
    simp
  rw [← h1, map_val_μ01, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

noncomputable def μ01sq : Measure (UnitI × UnitI) := μ01.prod μ01

instance instIsProbabilityMeasureμ01sq : IsProbabilityMeasure μ01sq := by
  dsimp [μ01sq]
  infer_instance

noncomputable def μ01cube : Measure (UnitI × UnitI × UnitI) := μ01.prod (μ01.prod μ01)

instance instIsProbabilityMeasureμ01cube : IsProbabilityMeasure μ01cube := by
  dsimp [μ01cube]
  infer_instance

lemma μ01_apply_preimage (s : Set ℝ) (hs : MeasurableSet s) :
    μ01 (Subtype.val ⁻¹' s) = volume (s ∩ Set.Icc (0 : ℝ) 1) := by
  have h1 := Measure.map_apply (μ := μ01) measurable_subtype_coe hs
  rw [map_val_μ01, Measure.restrict_apply hs] at h1
  exact h1.symm

lemma μ01_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    μ01 {x : UnitI | a < (x : ℝ) ∧ (x : ℝ) ≤ b} = ENNReal.ofReal (b - a) := by
  have hs : {x : UnitI | a < (x : ℝ) ∧ (x : ℝ) ≤ b} = Subtype.val ⁻¹' Set.Ioc a b := rfl
  rw [hs, μ01_apply_preimage _ measurableSet_Ioc]
  have hsub : Set.Ioc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc a b := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, and_iff_left_iff_imp]
    intro hx
    exact ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  rw [hsub, Real.volume_Ioc]

lemma μ01_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    μ01 {x : UnitI | a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b} = ENNReal.ofReal (b - a) := by
  have hs : {x : UnitI | a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b} = Subtype.val ⁻¹' Set.Icc a b := rfl
  rw [hs, μ01_apply_preimage _ measurableSet_Icc]
  have hsub : Set.Icc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc a b := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, and_iff_left_iff_imp]
    intro hx
    exact ⟨ha.trans hx.1, hx.2.trans hb⟩
  rw [hsub, Real.volume_Icc]

lemma μ01_le_real {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (μ01 {x : UnitI | (x : ℝ) ≤ a}).toReal = a := by
  have hset : {x : UnitI | (x : ℝ) ≤ a} = {x : UnitI | 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ a} := by
    ext x
    simp [x.2.1]
  rw [hset, μ01_Icc le_rfl ha0 ha1, sub_zero, ENNReal.toReal_ofReal ha0]

/-- Space W of measurable symmetric functions [0,1]^2 -> [0,1]. -/
structure Graphon where
  toFun : UnitI × UnitI → ℝ
  measurable : Measurable toFun
  symm : ∀ x y : UnitI, toFun (x, y) = toFun (y, x)
  nonneg : ∀ p : UnitI × UnitI, 0 ≤ toFun p
  le_one : ∀ p : UnitI × UnitI, toFun p ≤ 1

/-- Space Sigma of measure-preserving bijections [0,1] -> [0,1]. -/
structure MPBij where
  equiv : UnitI ≃ᵐ UnitI
  mp : MeasurePreserving equiv μ01 μ01

def MPBij.id : MPBij where
  equiv := MeasurableEquiv.refl UnitI
  mp := MeasurePreserving.id μ01

def MPBij.symm (σ : MPBij) : MPBij where
  equiv := σ.equiv.symm
  mp := σ.mp.symm σ.equiv

def MPBij.comp (σ₁ σ₂ : MPBij) : MPBij where
  equiv := σ₂.equiv.trans σ₁.equiv
  mp := σ₁.mp.comp σ₂.mp

lemma MPBij.prod_mp (σ : MPBij) :
    MeasurePreserving (Prod.map σ.equiv σ.equiv) μ01sq μ01sq :=
  σ.mp.prod σ.mp

def Graphon.pullback (f : Graphon) (σ : MPBij) : Graphon where
  toFun := fun p => f.toFun (σ.equiv p.1, σ.equiv p.2)
  measurable := f.measurable.comp (σ.equiv.measurable.prodMap σ.equiv.measurable)
  symm := fun x y => f.symm (σ.equiv x) (σ.equiv y)
  nonneg := fun p => f.nonneg (σ.equiv p.1, σ.equiv p.2)
  le_one := fun p => f.le_one (σ.equiv p.1, σ.equiv p.2)

lemma Graphon.integrable (f : Graphon) : Integrable f.toFun μ01sq := by
  refine Integrable.of_bound f.measurable.aestronglyMeasurable 1 (Eventually.of_forall ?_)
  intro p
  rw [Real.norm_eq_abs, abs_of_nonneg (f.nonneg p)]
  exact f.le_one p

lemma Graphon.integrable_sub (f g : Graphon) : Integrable (fun p => f.toFun p - g.toFun p) μ01sq :=
  f.integrable.sub g.integrable

/-- Cut distance d_Box on W (eq. 1.5). -/
noncomputable def cutDist (f g : Graphon) : ℝ :=
  sSup {r : ℝ | ∃ S T : Set UnitI, MeasurableSet S ∧ MeasurableSet T ∧
    r = |∫ p in S ×ˢ T, (f.toFun p - g.toFun p) ∂μ01sq|}

lemma cutDist_set_nonempty (f g : Graphon) :
    {r : ℝ | ∃ S T : Set UnitI, MeasurableSet S ∧ MeasurableSet T ∧
      r = |∫ p in S ×ˢ T, (f.toFun p - g.toFun p) ∂μ01sq|}.Nonempty :=
  ⟨0, ∅, ∅, MeasurableSet.empty, MeasurableSet.empty, by simp⟩

lemma abs_setIntegral_graphon_sub_le_one (f g : Graphon) (S T : Set UnitI) :
    |∫ p in S ×ˢ T, (f.toFun p - g.toFun p) ∂μ01sq| ≤ 1 := by
  have hbound : ∀ p : UnitI × UnitI, |f.toFun p - g.toFun p| ≤ (1 : ℝ) := by
    intro p
    rw [abs_le]
    constructor <;> linarith [f.nonneg p, f.le_one p, g.nonneg p, g.le_one p]
  calc |∫ p in S ×ˢ T, (f.toFun p - g.toFun p) ∂μ01sq|
      ≤ ∫ p in S ×ˢ T, |f.toFun p - g.toFun p| ∂μ01sq := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := μ01sq.restrict (S ×ˢ T)) (fun p => f.toFun p - g.toFun p)
    _ ≤ ∫ _p in S ×ˢ T, (1 : ℝ) ∂μ01sq :=
        integral_mono (f.integrable_sub g).integrableOn.abs
          (integrable_const (1 : ℝ)).integrableOn hbound
    _ = (μ01sq (S ×ˢ T)).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    _ ≤ 1 := by
        have hm : μ01sq (S ×ˢ T) ≤ μ01sq Set.univ := measure_mono (Set.subset_univ _)
        rw [measure_univ] at hm
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm)

lemma cutDist_set_bddAbove (f g : Graphon) :
    BddAbove {r : ℝ | ∃ S T : Set UnitI, MeasurableSet S ∧ MeasurableSet T ∧
      r = |∫ p in S ×ˢ T, (f.toFun p - g.toFun p) ∂μ01sq|} := by
  refine ⟨1, ?_⟩
  rintro r ⟨S, T, _, _, rfl⟩
  exact abs_setIntegral_graphon_sub_le_one f g S T

lemma abs_setIntegral_sub_le_cutDist (f g : Graphon) {S T : Set UnitI}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    |∫ p in S ×ˢ T, (f.toFun p - g.toFun p) ∂μ01sq| ≤ cutDist f g :=
  le_csSup (cutDist_set_bddAbove f g) ⟨S, T, hS, hT, rfl⟩

lemma cutDist_nonneg (f g : Graphon) : 0 ≤ cutDist f g := by
  have h := abs_setIntegral_sub_le_cutDist f g MeasurableSet.empty MeasurableSet.empty
  simpa using h

lemma cutDist_self (f : Graphon) : cutDist f f = 0 := by
  apply le_antisymm _ (cutDist_nonneg f f)
  apply csSup_le (cutDist_set_nonempty f f)
  rintro r ⟨S, T, _, _, rfl⟩
  simp

lemma cutDist_symm (f g : Graphon) : cutDist f g = cutDist g f := by
  have hset : {r : ℝ | ∃ S T : Set UnitI, MeasurableSet S ∧ MeasurableSet T ∧
      r = |∫ p in S ×ˢ T, (f.toFun p - g.toFun p) ∂μ01sq|} =
      {r : ℝ | ∃ S T : Set UnitI, MeasurableSet S ∧ MeasurableSet T ∧
      r = |∫ p in S ×ˢ T, (g.toFun p - f.toFun p) ∂μ01sq|} := by
    ext r
    constructor <;> rintro ⟨S, T, hS, hT, rfl⟩ <;> refine ⟨S, T, hS, hT, ?_⟩
    · have : (fun p => f.toFun p - g.toFun p) = fun p => -(g.toFun p - f.toFun p) := by
        ext p; ring
      rw [this, integral_neg, abs_neg]
    · have : (fun p => g.toFun p - f.toFun p) = fun p => -(f.toFun p - g.toFun p) := by
        ext p; ring
      rw [this, integral_neg, abs_neg]
  simp only [cutDist, hset]

lemma cutDist_triangle (f g h : Graphon) : cutDist f h ≤ cutDist f g + cutDist g h := by
  apply csSup_le (cutDist_set_nonempty f h)
  rintro r ⟨S, T, hS, hT, rfl⟩
  have hsplit : (fun p => f.toFun p - h.toFun p) =
      fun p => (f.toFun p - g.toFun p) + (g.toFun p - h.toFun p) := by
    ext p; ring
  rw [hsplit, integral_add (f.integrable_sub g).integrableOn (g.integrable_sub h).integrableOn]
  calc |∫ p in S ×ˢ T, (f.toFun p - g.toFun p) ∂μ01sq +
          ∫ p in S ×ˢ T, (g.toFun p - h.toFun p) ∂μ01sq|
      ≤ |∫ p in S ×ˢ T, (f.toFun p - g.toFun p) ∂μ01sq| +
          |∫ p in S ×ˢ T, (g.toFun p - h.toFun p) ∂μ01sq| := abs_add_le _ _
    _ ≤ cutDist f g + cutDist g h :=
        add_le_add (abs_setIntegral_sub_le_cutDist f g hS hT)
          (abs_setIntegral_sub_le_cutDist g h hS hT)

lemma integral_pullback_eq (φ : UnitI × UnitI → ℝ) (σ : MPBij) :
    ∫ p, φ (σ.equiv p.1, σ.equiv p.2) ∂μ01sq = ∫ p, φ p ∂μ01sq := by
  have hemb := (σ.equiv.prodCongr σ.equiv).measurableEmbedding
  have hmp : MeasurePreserving (σ.equiv.prodCongr σ.equiv) μ01sq μ01sq := σ.prod_mp
  exact hmp.integral_comp hemb φ

lemma setIntegral_pullback_eq (φ : UnitI × UnitI → ℝ) (σ : MPBij) (S T : Set UnitI) :
    ∫ p in S ×ˢ T, φ (σ.equiv p.1, σ.equiv p.2) ∂μ01sq =
      ∫ p in (σ.equiv '' S) ×ˢ (σ.equiv '' T), φ p ∂μ01sq := by
  have he : (σ.equiv.prodCongr σ.equiv) ⁻¹' ((σ.equiv '' S) ×ˢ (σ.equiv '' T)) = S ×ˢ T := by
    ext ⟨x, y⟩
    change σ.equiv x ∈ σ.equiv '' S ∧ σ.equiv y ∈ σ.equiv '' T ↔ x ∈ S ∧ y ∈ T
    rw [σ.equiv.injective.mem_set_image, σ.equiv.injective.mem_set_image]
  have hemb := (σ.equiv.prodCongr σ.equiv).measurableEmbedding
  have hmp : MeasurePreserving (σ.equiv.prodCongr σ.equiv) μ01sq μ01sq := σ.prod_mp
  have h := hmp.setIntegral_preimage_emb hemb φ ((σ.equiv '' S) ×ˢ (σ.equiv '' T))
  rw [he] at h
  exact h

lemma cutDist_pullback (f g : Graphon) (σ : MPBij) :
    cutDist (f.pullback σ) (g.pullback σ) = cutDist f g := by
  apply le_antisymm
  · apply csSup_le (cutDist_set_nonempty _ _)
    rintro r ⟨S, T, hS, hT, rfl⟩
    have hS' : MeasurableSet (σ.equiv '' S) :=
      σ.equiv.measurableEmbedding.measurableSet_image.mpr hS
    have hT' : MeasurableSet (σ.equiv '' T) :=
      σ.equiv.measurableEmbedding.measurableSet_image.mpr hT
    have heq := setIntegral_pullback_eq (fun p => f.toFun p - g.toFun p) σ S T
    simpa [Graphon.pullback, heq] using abs_setIntegral_sub_le_cutDist f g hS' hT'
  · apply csSup_le (cutDist_set_nonempty _ _)
    rintro r ⟨S, T, hS, hT, rfl⟩
    have hS' : MeasurableSet (σ.equiv ⁻¹' S) := σ.equiv.measurable hS
    have hT' : MeasurableSet (σ.equiv ⁻¹' T) := σ.equiv.measurable hT
    have heq := setIntegral_pullback_eq (fun p => f.toFun p - g.toFun p) σ (σ.equiv ⁻¹' S) (σ.equiv ⁻¹' T)
    rw [σ.equiv.image_preimage, σ.equiv.image_preimage] at heq
    simpa [Graphon.pullback, ← heq] using
      abs_setIntegral_sub_le_cutDist (f.pullback σ) (g.pullback σ) hS' hT'

lemma Graphon.pullback_id (f : Graphon) : f.pullback MPBij.id = f := by
  cases f; rfl

lemma Graphon.pullback_comp (f : Graphon) (σ₁ σ₂ : MPBij) :
    (f.pullback σ₁).pullback σ₂ = f.pullback (σ₁.comp σ₂) := by
  cases f; rfl

lemma Graphon.pullback_symm_self (f : Graphon) (σ : MPBij) :
    (f.pullback σ).pullback σ.symm = f := by
  cases f
  simp only [Graphon.pullback, MPBij.symm, MeasurableEquiv.apply_symm_apply]

/-- Cut pseudometric delta_Box on W. -/
noncomputable def cutMetric (f g : Graphon) : ℝ :=
  sInf {r : ℝ | ∃ σ : MPBij, r = cutDist f (g.pullback σ)}

lemma cutMetric_set_nonempty (f g : Graphon) :
    {r : ℝ | ∃ σ : MPBij, r = cutDist f (g.pullback σ)}.Nonempty :=
  ⟨cutDist f (g.pullback MPBij.id), MPBij.id, rfl⟩

lemma cutMetric_set_bddBelow (f g : Graphon) :
    BddBelow {r : ℝ | ∃ σ : MPBij, r = cutDist f (g.pullback σ)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨σ, rfl⟩
  exact cutDist_nonneg f (g.pullback σ)

lemma cutMetric_le_cutDist_pullback (f g : Graphon) (σ : MPBij) :
    cutMetric f g ≤ cutDist f (g.pullback σ) :=
  csInf_le (cutMetric_set_bddBelow f g) ⟨σ, rfl⟩

lemma cutMetric_le_cutDist (f g : Graphon) : cutMetric f g ≤ cutDist f g := by
  simpa [Graphon.pullback_id] using cutMetric_le_cutDist_pullback f g MPBij.id

lemma cutMetric_nonneg (f g : Graphon) : 0 ≤ cutMetric f g :=
  le_csInf (cutMetric_set_nonempty f g) (by rintro r ⟨σ, rfl⟩; exact cutDist_nonneg _ _)

lemma cutMetric_self (f : Graphon) : cutMetric f f = 0 :=
  le_antisymm ((cutMetric_le_cutDist f f).trans (cutDist_self f).le) (cutMetric_nonneg f f)

lemma cutMetric_symm (f g : Graphon) : cutMetric f g = cutMetric g f := by
  apply le_antisymm
  · apply le_csInf (cutMetric_set_nonempty g f)
    rintro r ⟨σ, rfl⟩
    calc cutMetric f g ≤ cutDist f (g.pullback σ.symm) := cutMetric_le_cutDist_pullback f g σ.symm
      _ = cutDist (f.pullback σ) ((g.pullback σ.symm).pullback σ) := (cutDist_pullback _ _ σ).symm
      _ = cutDist (f.pullback σ) g := by
          have : (g.pullback σ.symm).pullback σ = g := by
            cases g; simp [Graphon.pullback, MPBij.symm]
          rw [this]
      _ = cutDist g (f.pullback σ) := cutDist_symm _ _
  · apply le_csInf (cutMetric_set_nonempty f g)
    rintro r ⟨σ, rfl⟩
    calc cutMetric g f ≤ cutDist g (f.pullback σ.symm) := cutMetric_le_cutDist_pullback g f σ.symm
      _ = cutDist (g.pullback σ) ((f.pullback σ.symm).pullback σ) := (cutDist_pullback _ _ σ).symm
      _ = cutDist (g.pullback σ) f := by
          have : (f.pullback σ.symm).pullback σ = f := by
            cases f; simp [Graphon.pullback, MPBij.symm]
          rw [this]
      _ = cutDist f (g.pullback σ) := cutDist_symm _ _

lemma cutMetric_triangle (f g h : Graphon) : cutMetric f h ≤ cutMetric f g + cutMetric g h := by
  have h1 : ∀ σ₁ σ₂ : MPBij, cutMetric f h ≤ cutDist f (g.pullback σ₁) + cutDist g (h.pullback σ₂) := by
    intro σ₁ σ₂
    calc cutMetric f h ≤ cutDist f (h.pullback (σ₂.comp σ₁)) :=
          cutMetric_le_cutDist_pullback f h (σ₂.comp σ₁)
      _ ≤ cutDist f (g.pullback σ₁) + cutDist (g.pullback σ₁) ((h.pullback σ₂).pullback σ₁) := by
          rw [Graphon.pullback_comp]
          exact cutDist_triangle _ _ _
      _ = cutDist f (g.pullback σ₁) + cutDist g (h.pullback σ₂) := by
          rw [cutDist_pullback]
  have h2 : ∀ σ₁ : MPBij, cutMetric f h - cutDist f (g.pullback σ₁) ≤ cutMetric g h := by
    intro σ₁
    apply le_csInf (cutMetric_set_nonempty g h)
    rintro r ⟨σ₂, rfl⟩
    linarith [h1 σ₁ σ₂]
  have h3 : cutMetric f h - cutMetric g h ≤ cutMetric f g := by
    apply le_csInf (cutMetric_set_nonempty f g)
    rintro r ⟨σ₁, rfl⟩
    linarith [h2 σ₁]
  linarith

noncomputable instance instPseudoMetricSpaceGraphon : PseudoMetricSpace Graphon where
  dist := cutMetric
  dist_self := cutMetric_self
  dist_comm := cutMetric_symm
  dist_triangle := cutMetric_triangle

/-- Quotient metric space W~ = SeparationQuotient W under delta_Box. -/
abbrev GraphonQuot : Type := SeparationQuotient Graphon

noncomputable abbrev toQuot : Graphon → GraphonQuot := SeparationQuotient.mk

lemma toQuot_out (w : GraphonQuot) : toQuot w.out = w := Quotient.out_eq w

lemma dist_toQuot (f g : Graphon) : dist (toQuot f) (toQuot g) = cutMetric f g :=
  SeparationQuotient.dist_mk f g

/-- Rate function I_p on [0,1] (eq. 2.1), handling 0 log 0 = 0 explicitly. -/
noncomputable def ipScalar (p u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (if u = 0 then 0 else u * Real.log (u / p)) +
  (1 / 2 : ℝ) * (if u = 1 then 0 else (1 - u) * Real.log ((1 - u) / (1 - p)))

lemma ipScalar_eq_raw (p u : ℝ) :
    ipScalar p u = (1 / 2 : ℝ) * (u * Real.log (u / p)) +
      (1 / 2 : ℝ) * ((1 - u) * Real.log ((1 - u) / (1 - p))) := by
  dsimp [ipScalar]
  by_cases h0 : u = 0 <;> by_cases h1 : u = 1 <;> simp [h0, h1]

lemma ipScalar_zero (p : ℝ) : ipScalar p 0 = (1 / 2 : ℝ) * Real.log (1 / (1 - p)) := by
  simp [ipScalar]

lemma ipScalar_one (p : ℝ) : ipScalar p 1 = (1 / 2 : ℝ) * Real.log (1 / p) := by
  simp [ipScalar]

lemma ipScalar_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : ipScalar p p = 0 := by
  rw [ipScalar_eq_raw]
  have hp0' : p ≠ 0 := ne_of_gt hp0
  have hp1' : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  simp [div_self hp0', div_self hp1']

lemma continuousOn_ipScalar {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousOn (ipScalar p) (Set.Icc 0 1) := by
  have heq : Set.EqOn (ipScalar p) (fun u =>
      (1 / 2 : ℝ) * (u * Real.log u - u * Real.log p) +
      (1 / 2 : ℝ) * ((1 - u) * Real.log (1 - u) - (1 - u) * Real.log (1 - p))) (Set.Icc 0 1) := by
    intro u hu
    rw [ipScalar_eq_raw]
    have h1 : u * Real.log (u / p) = u * Real.log u - u * Real.log p := by
      by_cases hu0 : u = 0
      · simp [hu0]
      · rw [Real.log_div hu0 (ne_of_gt hp0)]; ring
    have h2 : (1 - u) * Real.log ((1 - u) / (1 - p)) =
        (1 - u) * Real.log (1 - u) - (1 - u) * Real.log (1 - p) := by
      by_cases hu1 : u = 1
      · simp [hu1]
      · have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
        rw [Real.log_div h1u (ne_of_gt (sub_pos.mpr hp1))]; ring
    rw [h1, h2]
  refine ContinuousOn.congr ?_ heq
  have hc1 : Continuous (fun u : ℝ => u * Real.log u) := Real.continuous_mul_log
  have hc2 : Continuous (fun u : ℝ => (1 - u) * Real.log (1 - u)) :=
    hc1.comp (continuous_const.sub continuous_id)
  fun_prop

lemma hasDerivAt_ipScalar {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (ipScalar p) ((1 / 2 : ℝ) * Real.log (u * (1 - p) / (p * (1 - u)))) u := by
  have hev : ipScalar p =ᶠ[nhds u] (fun x =>
      (1 / 2 : ℝ) * (x * Real.log x - x * Real.log p) +
      (1 / 2 : ℝ) * ((1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - p))) := by
    filter_upwards [Ioo_mem_nhds hu0 hu1] with x hx
    rw [ipScalar_eq_raw]
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have h1x : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
    rw [Real.log_div hx0 (ne_of_gt hp0), Real.log_div h1x (ne_of_gt (sub_pos.mpr hp1))]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd1 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log u + 1) u := by
    refine ((hasDerivAt_id' u).mul (Real.hasDerivAt_log (ne_of_gt hu0))).congr_deriv ?_
    rw [one_mul, mul_inv_cancel₀ hu0.ne']
  have hd2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - u) + 1)) u := by
    have h1u : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr hu1)
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      refine ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv ?_; ring
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - u)⁻¹) u := by
      refine ((Real.hasDerivAt_log h1u).comp u hsub).congr_deriv ?_; ring
    refine (hsub.mul hlog).congr_deriv ?_
    rw [mul_neg, mul_inv_cancel₀ h1u]
    ring
  have hd3 : HasDerivAt (fun x : ℝ => x * Real.log p) (Real.log p) u := by
    refine ((hasDerivAt_id' u).mul_const (Real.log p)).congr_deriv ?_; ring
  have hd4 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - p)) (-Real.log (1 - p)) u := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      refine ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv ?_; ring
    refine (hsub.mul_const (Real.log (1 - p))).congr_deriv ?_; ring
  have htot := ((hd1.sub hd3).const_mul (1 / 2 : ℝ)).add ((hd2.sub hd4).const_mul (1 / 2 : ℝ))
  refine htot.congr_deriv ?_
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [Real.log_div (mul_pos hu0 h1p).ne' (mul_pos hp0 h1u).ne',
      Real.log_mul hu0.ne' h1p.ne', Real.log_mul hp0.ne' h1u.ne']
  ring

lemma ipScalar_deriv_strictMono {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (fun u => (1 / 2 : ℝ) * Real.log (u * (1 - p) / (p * (1 - u)))) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.log_lt_log
  · exact div_pos (mul_pos ha.1 (sub_pos.mpr hp1)) (mul_pos hp0 (sub_pos.mpr ha.2))
  · rw [div_lt_div_iff₀ (mul_pos hp0 (sub_pos.mpr ha.2)) (mul_pos hp0 (sub_pos.mpr hb.2))]
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have : a * (1 - b) < b * (1 - a) := by nlinarith
    nlinarith [mul_pos hp0 h1p]

lemma ipScalar_tangent_le {p u₀ u : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ipScalar p u₀ + ((1 / 2 : ℝ) * Real.log (u₀ * (1 - p) / (p * (1 - u₀)))) * (u - u₀) ≤
      ipScalar p u := by
  set c := (1 / 2 : ℝ) * Real.log (u₀ * (1 - p) / (p * (1 - u₀)))
  let g : ℝ → ℝ := fun x => ipScalar p x - (ipScalar p u₀ + c * (x - u₀))
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    (continuousOn_ipScalar hp0 hp1).sub (by fun_prop)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g ((1 / 2 : ℝ) * Real.log (x * (1 - p) / (p * (1 - x))) - c) x := by
    intro x hx
    have hd := hasDerivAt_ipScalar hp0 hp1 hx.1 hx.2
    have hdlin : HasDerivAt (fun t : ℝ => ipScalar p u₀ + c * (t - u₀)) c x := by
      refine ((hasDerivAt_const x (ipScalar p u₀)).add
        (((hasDerivAt_id' x).sub_const u₀).const_mul c)).congr_deriv ?_; ring
    exact hd.sub hdlin
  have hmono := ipScalar_deriv_strictMono hp0 hp1
  rcases lt_trichotomy u u₀ with hlt | rfl | hgt
  · have hanti : AntitoneOn g (Set.Icc u u₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc u u₀)
      · exact hcont.mono (Set.Icc_subset_Icc hu0 hu₀1.le)
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x ⟨hu0.trans_lt hx.1, hx.2.trans hu₀1⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv x ⟨hu0.trans_lt hx.1, hx.2.trans hu₀1⟩).deriv]
        exact sub_nonpos.mpr (hmono ⟨hu0.trans_lt hx.1, hx.2.trans hu₀1⟩ ⟨hu₀0, hu₀1⟩ hx.2).le
    have hgu := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    simp only [g, sub_self, mul_zero, add_zero] at hgu
    linarith
  · simp
  · have hinc : MonotoneOn g (Set.Icc u₀ u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc u₀ u)
      · exact hcont.mono (Set.Icc_subset_Icc hu₀0.le hu1)
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x ⟨hu₀0.trans hx.1, hx.2.trans_le hu1⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv x ⟨hu₀0.trans hx.1, hx.2.trans_le hu1⟩).deriv]
        exact sub_nonneg.mpr (hmono ⟨hu₀0, hu₀1⟩ ⟨hu₀0.trans hx.1, hx.2.trans_le hu1⟩ hx.1).le
    have hgu := hinc ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
    simp only [g, sub_self, mul_zero, add_zero] at hgu
    linarith

lemma ipScalar_convexOn {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ConvexOn ℝ (Set.Icc 0 1) (ipScalar p) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  set u₀ := a * x + b * y
  have hu₀0 : 0 ≤ u₀ := by nlinarith [hx.1, hy.1]
  have hu₀1 : u₀ ≤ 1 := by nlinarith [hx.2, hy.2]
  by_cases h0 : u₀ = 0
  · rw [h0]
    have hu_eq : a * x + b * y = 0 := h0
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1] at hu_eq
      have hy0 : y = 0 := by linarith
      rw [ha0, hb1, hy0]; simp
    · by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        rw [ha1, hb0] at hu_eq
        have hx0 : x = 0 := by linarith
        rw [ha1, hb0, hx0]; simp
      · have hx0 : x = 0 := by nlinarith [hx.1, hy.1, lt_of_le_of_ne ha (Ne.symm ha0)]
        have hy0 : y = 0 := by nlinarith [hx.1, hy.1, lt_of_le_of_ne hb (Ne.symm hb0)]
        rw [hx0, hy0]
        have : a * ipScalar p 0 + b * ipScalar p 0 = (a + b) * ipScalar p 0 := by ring
        rw [this, hab, one_mul]
  · by_cases h1 : u₀ = 1
    · rw [h1]
      have hu_eq : a * x + b * y = 1 := h1
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1] at hu_eq
        have hy1 : y = 1 := by linarith
        rw [ha0, hb1, hy1]; simp
      · by_cases hb0 : b = 0
        · have ha1 : a = 1 := by linarith
          rw [ha1, hb0] at hu_eq
          have hx1 : x = 1 := by linarith
          rw [ha1, hb0, hx1]; simp
        · have hx1 : x = 1 := by nlinarith [hx.2, hy.2, lt_of_le_of_ne ha (Ne.symm ha0)]
          have hy1 : y = 1 := by nlinarith [hx.2, hy.2, lt_of_le_of_ne hb (Ne.symm hb0)]
          rw [hx1, hy1]
          have : a * ipScalar p 1 + b * ipScalar p 1 = (a + b) * ipScalar p 1 := by ring
          rw [this, hab, one_mul]
    · have hlt0 : 0 < u₀ := lt_of_le_of_ne hu₀0 (Ne.symm h0)
      have hlt1 : u₀ < 1 := lt_of_le_of_ne hu₀1 h1
      have htx := ipScalar_tangent_le hp0 hp1 hlt0 hlt1 hx.1 hx.2
      have hty := ipScalar_tangent_le hp0 hp1 hlt0 hlt1 hy.1 hy.2
      set c := (1 / 2 : ℝ) * Real.log (u₀ * (1 - p) / (p * (1 - u₀)))
      have hm1 := mul_le_mul_of_nonneg_left htx ha
      have hm2 := mul_le_mul_of_nonneg_left hty hb
      have hsum : a * (ipScalar p u₀ + c * (x - u₀)) + b * (ipScalar p u₀ + c * (y - u₀)) =
          ipScalar p u₀ := by
        calc a * (ipScalar p u₀ + c * (x - u₀)) + b * (ipScalar p u₀ + c * (y - u₀))
            = (a + b) * ipScalar p u₀ + c * ((a * x + b * y) - (a + b) * u₀) := by ring
          _ = ipScalar p u₀ := by rw [hab]; dsimp [u₀]; ring
      linarith

lemma ipScalar_nonneg {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ ipScalar p u := by
  have h := ipScalar_tangent_le hp0 hp1 hp0 hp1 hu0 hu1
  have hlog : p * (1 - p) / (p * (1 - p)) = 1 :=
    div_self (mul_pos hp0 (sub_pos.mpr hp1)).ne'
  rw [ipScalar_self hp0 hp1, hlog, Real.log_one] at h
  linarith

lemma ipScalar_ge_sq {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (u - p) ^ 2 ≤ ipScalar p u := by
  let g : ℝ → ℝ := fun x => ipScalar p x - (x - p) ^ 2
  let dg : ℝ → ℝ := fun x => (1 / 2 : ℝ) * Real.log (x * (1 - p) / (p * (1 - x))) - 2 * (x - p)
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    (continuousOn_ipScalar hp0 hp1).sub (by fun_prop)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (dg x) x := by
    intro x hx
    have hd1 := hasDerivAt_ipScalar hp0 hp1 hx.1 hx.2
    have hd2 : HasDerivAt (fun t : ℝ => (t - p) ^ 2) (2 * (x - p)) x := by
      refine (((hasDerivAt_id' x).sub_const p).pow 2).congr_deriv ?_; ring
    exact hd1.sub hd2
  have hdg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt dg ((1 / 2 : ℝ) * (1 / (x * (1 - x))) - 2) x := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hdlog : HasDerivAt (fun t : ℝ => Real.log (t * (1 - p) / (p * (1 - t))))
        (1 / (x * (1 - x))) x := by
      have hev : (fun t : ℝ => Real.log (t * (1 - p) / (p * (1 - t)))) =ᶠ[nhds x]
          (fun t : ℝ => Real.log t + Real.log (1 - p) - Real.log p - Real.log (1 - t)) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        rw [Real.log_div (mul_pos ht.1 (sub_pos.mpr hp1)).ne' (mul_pos hp0 (sub_pos.mpr ht.2)).ne',
            Real.log_mul ht.1.ne' (sub_pos.mpr hp1).ne',
            Real.log_mul hp0.ne' (sub_pos.mpr ht.2).ne']
        ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have h1 := Real.hasDerivAt_log hx.1.ne'
      have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          refine ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv ?_; ring
        refine ((Real.hasDerivAt_log h1x.ne').comp x hsub).congr_deriv ?_; ring
      have htot := ((h1.add_const (Real.log (1 - p))).sub_const (Real.log p)).sub h2
      refine htot.congr_deriv ?_
      field_simp [hx.1.ne', h1x.ne']
      ring
    have hd2 : HasDerivAt (fun t : ℝ => 2 * (t - p)) 2 x := by
      refine (((hasDerivAt_id' x).sub_const p).const_mul (2 : ℝ)).congr_deriv ?_; ring
    exact (hdlog.const_mul (1 / 2 : ℝ)).sub hd2
  have hdg_mono : MonotoneOn dg (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · exact fun x hx => (hdg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hdg_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hdg_deriv x hx).deriv]
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have hprod : 0 < x * (1 - x) := mul_pos hx.1 h1x
      have hsq : x * (1 - x) ≤ (1 / 4 : ℝ) := by nlinarith [sq_nonneg (x - 1 / 2)]
      have hinv : (4 : ℝ) ≤ 1 / (x * (1 - x)) := by
        rw [le_div_iff₀ hprod]
        linarith
      linarith
  have hdgp : dg p = 0 := by
    simp [dg, div_self (mul_pos hp0 (sub_pos.mpr hp1)).ne']
  have hgp : g p = 0 := by simp [g, ipScalar_self hp0 hp1]
  rcases lt_trichotomy u p with hlt | rfl | hgt
  · have hanti : AntitoneOn g (Set.Icc u p) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc u p)
      · exact hcont.mono (Set.Icc_subset_Icc hu0 hp1.le)
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x ⟨hu0.trans_lt hx.1, hx.2.trans hp1⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv x ⟨hu0.trans_lt hx.1, hx.2.trans hp1⟩).deriv]
        calc dg x ≤ dg p := hdg_mono ⟨hu0.trans_lt hx.1, hx.2.trans hp1⟩ ⟨hp0, hp1⟩ hx.2.le
          _ = 0 := hdgp
    have hgu := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    rw [hgp] at hgu
    linarith [show g u = ipScalar p u - (u - p) ^ 2 from rfl]
  · simp [ipScalar_self hp0 hp1]
  · have hinc : MonotoneOn g (Set.Icc p u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc p u)
      · exact hcont.mono (Set.Icc_subset_Icc hp0.le hu1)
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x ⟨hp0.trans hx.1, hx.2.trans_le hu1⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv x ⟨hp0.trans hx.1, hx.2.trans_le hu1⟩).deriv]
        calc (0 : ℝ) = dg p := hdgp.symm
          _ ≤ dg x := hdg_mono ⟨hp0, hp1⟩ ⟨hp0.trans hx.1, hx.2.trans_le hu1⟩ hx.1.le
    have hgu := hinc ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
    rw [hgp] at hgu
    linarith [show g u = ipScalar p u - (u - p) ^ 2 from rfl]

lemma ipScalar_strictMonoOn_Icc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (ipScalar p) (Set.Icc p 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc p 1)
  · exact (continuousOn_ipScalar hp0 hp1).mono (Set.Icc_subset_Icc_left hp0.le)
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_ipScalar hp0 hp1 (hp0.trans hx.1) hx.2).deriv]
    apply mul_pos (by norm_num)
    apply Real.log_pos
    rw [one_lt_div (mul_pos hp0 (sub_pos.mpr hx.2))]
    nlinarith [hx.1, hx.2]

lemma ipScalar_dual_le {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (a : ℝ) :
    (1 / 2 : ℝ) * (a * u - Real.log (p * Real.exp a + (1 - p))) ≤ ipScalar p u := by
  have hden : 0 < p * Real.exp a + (1 - p) := by
    positivity [sub_pos.mpr hp1]
  set q := p * Real.exp a / (p * Real.exp a + (1 - p))
  have hq0 : 0 < q := div_pos (mul_pos hp0 (Real.exp_pos a)) hden
  have h1q : 1 - q = (1 - p) / (p * Real.exp a + (1 - p)) := by
    dsimp [q]; field_simp [hden.ne']; ring
  have hq1 : q < 1 := by
    rw [← sub_pos, h1q]
    exact div_pos (sub_pos.mpr hp1) hden
  have hnonneg : 0 ≤ ipScalar q u := ipScalar_nonneg hq0 hq1 hu0 hu1
  have hdiff : ipScalar p u - ipScalar q u =
      (1 / 2 : ℝ) * (a * u - Real.log (p * Real.exp a + (1 - p))) := by
    rw [ipScalar_eq_raw, ipScalar_eq_raw]
    have h1 : u * Real.log (u / p) - u * Real.log (u / q) =
        u * (a - Real.log (p * Real.exp a + (1 - p))) := by
      by_cases hu : u = 0
      · simp [hu]
      · rw [Real.log_div hu hp0.ne', Real.log_div hu hq0.ne']
        have hlogq : Real.log q = Real.log p + a - Real.log (p * Real.exp a + (1 - p)) := by
          dsimp [q]
          rw [Real.log_div (mul_pos hp0 (Real.exp_pos a)).ne' hden.ne',
              Real.log_mul hp0.ne' (Real.exp_pos a).ne', Real.log_exp]
        rw [hlogq]; ring
    have h2 : (1 - u) * Real.log ((1 - u) / (1 - p)) - (1 - u) * Real.log ((1 - u) / (1 - q)) =
        (1 - u) * (-Real.log (p * Real.exp a + (1 - p))) := by
      by_cases hu : u = 1
      · simp [hu]
      · have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
        rw [Real.log_div h1u (sub_pos.mpr hp1).ne', Real.log_div h1u (sub_pos.mpr hq1).ne']
        have hlog1q : Real.log (1 - q) = Real.log (1 - p) - Real.log (p * Real.exp a + (1 - p)) := by
          rw [h1q, Real.log_div (sub_pos.mpr hp1).ne' hden.ne']
        rw [hlog1q]; ring
    linarith
  linarith

lemma dual_lipschitz {p u a₁ a₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |(1 / 2 : ℝ) * (a₁ * u - Real.log (p * Real.exp a₁ + (1 - p))) -
      (1 / 2 : ℝ) * (a₂ * u - Real.log (p * Real.exp a₂ + (1 - p)))| ≤
      (1 / 2 : ℝ) * |a₁ - a₂| := by
  let ψ : ℝ → ℝ := fun a => a * u - Real.log (p * Real.exp a + (1 - p))
  have hd : ∀ a : ℝ, HasDerivAt ψ (u - p * Real.exp a / (p * Real.exp a + (1 - p))) a := by
    intro a
    have hden : 0 < p * Real.exp a + (1 - p) := by positivity [sub_pos.mpr hp1]
    have h1 : HasDerivAt (fun t : ℝ => t * u) u a := by
      refine ((hasDerivAt_id' a).mul_const u).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun t : ℝ => p * Real.exp t + (1 - p)) (p * Real.exp a) a := by
      refine (((Real.hasDerivAt_exp a).const_mul p).add_const (1 - p)).congr_deriv ?_; ring
    exact h1.sub (h2.log hden.ne')
  have hlip : LipschitzWith 1 ψ := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun a => (hd a).differentiableAt)
    intro a
    rw [(hd a).deriv]
    have hden : 0 < p * Real.exp a + (1 - p) := by positivity [sub_pos.mpr hp1]
    have hq0 : 0 ≤ p * Real.exp a / (p * Real.exp a + (1 - p)) := by positivity
    have hq1 : p * Real.exp a / (p * Real.exp a + (1 - p)) ≤ 1 := by
      rw [div_le_one hden]; linarith [sub_pos.mpr hp1]
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one, abs_le]
    constructor <;> linarith
  have hdist := hlip.dist_le_mul a₁ a₂
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hdist
  have : (1 / 2 : ℝ) * ψ a₁ - (1 / 2 : ℝ) * ψ a₂ = (1 / 2 : ℝ) * (ψ a₁ - ψ a₂) := by ring
  rw [show (1 / 2 : ℝ) * (a₁ * u - Real.log (p * Real.exp a₁ + (1 - p))) -
        (1 / 2 : ℝ) * (a₂ * u - Real.log (p * Real.exp a₂ + (1 - p))) =
        (1 / 2 : ℝ) * (ψ a₁ - ψ a₂) from this, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  exact mul_le_mul_of_nonneg_left hdist (by norm_num)

lemma ipScalar_bounded {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, ipScalar p u ≤ B := by
  refine ⟨max (ipScalar p 0) (ipScalar p 1), le_max_of_le_left (ipScalar_nonneg hp0 hp1 le_rfl zero_le_one), ?_⟩
  intro u hu
  have hconv := ipScalar_convexOn hp0 hp1
  have hu' : u = (1 - u) * 0 + u * 1 := by ring
  have h := hconv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (sub_nonneg.mpr hu.2) hu.1 (by ring)
  simp only [smul_eq_mul] at h
  rw [← hu'] at h
  have h1 : (1 - u) * ipScalar p 0 + u * ipScalar p 1 ≤
      (1 - u) * max (ipScalar p 0) (ipScalar p 1) + u * max (ipScalar p 0) (ipScalar p 1) :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hu.2))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hu.1)
  linarith

/-- Rate function I_p on W (eq. 2.2). -/
noncomputable def IpGraphon (p : ℝ) (f : Graphon) : ℝ :=
  ∫ z, ipScalar p (f.toFun z) ∂μ01sq

lemma IpGraphon_integrable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : Graphon) :
    Integrable (fun z => ipScalar p (f.toFun z)) μ01sq := by
  rcases ipScalar_bounded hp0 hp1 with ⟨B, hB0, hB⟩
  have hm : Measurable (fun z => ipScalar p (f.toFun z)) := by
    have hcomp : (fun z => ipScalar p (f.toFun z)) =
        (fun x : UnitI => ipScalar p (x : ℝ)) ∘ (fun z => (⟨f.toFun z, f.nonneg z, f.le_one z⟩ : UnitI)) := rfl
    rw [hcomp]
    have hc : Continuous (fun x : UnitI => ipScalar p (x : ℝ)) :=
      (continuousOn_ipScalar hp0 hp1).comp_continuous continuous_subtype_val (fun x => x.2)
    exact hc.measurable.comp (f.measurable.subtype_mk)
  refine Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall ?_)
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (ipScalar_nonneg hp0 hp1 (f.nonneg z) (f.le_one z))]
  exact hB _ ⟨f.nonneg z, f.le_one z⟩

lemma IpGraphon_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : Graphon) :
    0 ≤ IpGraphon p f :=
  integral_nonneg (fun z => ipScalar_nonneg hp0 hp1 (f.nonneg z) (f.le_one z))

lemma IpGraphon_pullback (p : ℝ) (f : Graphon) (σ : MPBij) :
    IpGraphon p (f.pullback σ) = IpGraphon p f :=
  integral_pullback_eq (fun z => ipScalar p (f.toFun z)) σ

/-- Rate function I_p descended to W~ via representative. -/
noncomputable def IpQuot (p : ℝ) (w : GraphonQuot) : ℝ :=
  IpGraphon p w.out

/-- Finite linear combination of measurable rectangles on [0,1]^2. -/
def IsRectLin (b : UnitI × UnitI → ℝ) : Prop :=
  ∃ l : List (ℝ × Set UnitI × Set UnitI),
    (∀ x ∈ l, MeasurableSet x.2.1 ∧ MeasurableSet x.2.2) ∧
    ∀ p, b p = (l.map (fun x => (x.2.1 ×ˢ x.2.2).indicator (fun _ => x.1) p)).sum

lemma IsRectLin.measurable {b : UnitI × UnitI → ℝ} (hb : IsRectLin b) : Measurable b := by
  rcases hb with ⟨l, hl, hfun⟩
  have : b = fun p => (l.map (fun x => (x.2.1 ×ˢ x.2.2).indicator (fun _ => x.1) p)).sum :=
    funext hfun
  rw [this]
  clear hfun this b
  induction l with
  | nil => simpa using measurable_const
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := hl x (by simp)
    have hm1 : Measurable (fun p : UnitI × UnitI => (x.2.1 ×ˢ x.2.2).indicator (fun _ => x.1) p) :=
      measurable_const.indicator (hx.1.prod hx.2)
    exact hm1.add (ih (fun y hy => hl y (by simp [hy])))

lemma IsRectLin.bounded {b : UnitI × UnitI → ℝ} (hb : IsRectLin b) :
    ∃ C : ℝ, ∀ p, |b p| ≤ C := by
  rcases hb with ⟨l, hl, hfun⟩
  refine ⟨(l.map (fun x => |x.1|)).sum, fun p => ?_⟩
  rw [hfun p]
  clear hl hfun b
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    calc |(x.2.1 ×ˢ x.2.2).indicator (fun _ => x.1) p +
            (xs.map (fun y => (y.2.1 ×ˢ y.2.2).indicator (fun _ => y.1) p)).sum|
        ≤ |(x.2.1 ×ˢ x.2.2).indicator (fun _ => x.1) p| +
            |(xs.map (fun y => (y.2.1 ×ˢ y.2.2).indicator (fun _ => y.1) p)).sum| := abs_add_le _ _
      _ ≤ |x.1| + (xs.map (fun y => |y.1|)).sum :=
          add_le_add (by by_cases hp : p ∈ x.2.1 ×ˢ x.2.2 <;> simp [hp, abs_nonneg]) ih

lemma IsRectLin.integrable {b : UnitI × UnitI → ℝ} (hb : IsRectLin b) : Integrable b μ01sq := by
  rcases hb.bounded with ⟨C, hC⟩
  exact Integrable.of_bound hb.measurable.aestronglyMeasurable C
    (Eventually.of_forall (fun p => by simpa [Real.norm_eq_abs] using hC p))

lemma IsRectLin.zero : IsRectLin (fun _ => (0 : ℝ)) := ⟨[], by simp, by simp⟩

lemma IsRectLin.rect {S T : Set UnitI} (hS : MeasurableSet S) (hT : MeasurableSet T) (c : ℝ) :
    IsRectLin (fun p => (S ×ˢ T).indicator (fun _ => c) p) :=
  ⟨[(c, S, T)], by simp [hS, hT], by intro p; simp⟩

lemma IsRectLin.add {b₁ b₂ : UnitI × UnitI → ℝ} (h₁ : IsRectLin b₁) (h₂ : IsRectLin b₂) :
    IsRectLin (fun p => b₁ p + b₂ p) := by
  rcases h₁ with ⟨l₁, hl₁, hf₁⟩
  rcases h₂ with ⟨l₂, hl₂, hf₂⟩
  refine ⟨l₁ ++ l₂, ?_, fun p => ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hl₁ x h
    · exact hl₂ x h
  · simp [hf₁ p, hf₂ p, List.map_append, List.sum_append]

lemma IsRectLin.smul (c : ℝ) {b : UnitI × UnitI → ℝ} (hb : IsRectLin b) :
    IsRectLin (fun p => c * b p) := by
  rcases hb with ⟨l, hl, hf⟩
  refine ⟨l.map (fun x => (c * x.1, x.2.1, x.2.2)), ?_, fun p => ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact hl y hy
  · dsimp only
    rw [hf p]
    clear hl hf b
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ih]
      congr 1
      by_cases hp : p ∈ x.2.1 ×ˢ x.2.2
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]

lemma IsRectLin.sub {b₁ b₂ : UnitI × UnitI → ℝ} (h₁ : IsRectLin b₁) (h₂ : IsRectLin b₂) :
    IsRectLin (fun p => b₁ p - b₂ p) := by
  simpa [sub_eq_add_neg] using h₁.add (h₂.smul (-1))

lemma IsRectLin.mul_rect {b : UnitI × UnitI → ℝ} (hb : IsRectLin b)
    {S T : Set UnitI} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    IsRectLin ((S ×ˢ T).indicator b) := by
  rcases hb with ⟨l, hl, hf⟩
  refine ⟨l.map (fun x => (x.1, x.2.1 ∩ S, x.2.2 ∩ T)), ?_, fun p => ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact ⟨(hl y hy).1.inter hS, (hl y hy).2.inter hT⟩
  · by_cases hp : p ∈ S ×ˢ T
    · rw [Set.indicator_of_mem hp, hf p]
      clear hl hf b
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        congr 1
        have hmem : p ∈ (x.2.1 ∩ S) ×ˢ (x.2.2 ∩ T) ↔ p ∈ x.2.1 ×ˢ x.2.2 := by
          simp [Set.mem_prod, hp.1, hp.2]
        by_cases hx : p ∈ x.2.1 ×ˢ x.2.2
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mp hx)]
    · rw [Set.indicator_of_notMem hp]
      clear hl hf b
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hmem : p ∉ (x.2.1 ∩ S) ×ˢ (x.2.2 ∩ T) := fun h => hp ⟨h.1.2, h.2.2⟩
        rw [Set.indicator_of_notMem hmem, zero_add, ← ih]

lemma IsRectLin.finUnion_rect (N : ℕ) (S T : ℕ → Set UnitI)
    (hS : ∀ i, MeasurableSet (S i)) (hT : ∀ i, MeasurableSet (T i)) :
    IsRectLin (Set.indicator (⋃ i < N, S i ×ˢ T i) (fun _ => (1 : ℝ))) := by
  induction N with
  | zero =>
    have : Set.indicator (⋃ i < 0, S i ×ˢ T i) (fun _ => (1 : ℝ)) = fun _ => 0 := by
      ext p; simp
    rw [this]
    exact IsRectLin.zero
  | succ k ih =>
    set U := ⋃ i < k, S i ×ˢ T i
    set R := S k ×ˢ T k
    have hunion : (⋃ i < k + 1, S i ×ˢ T i) = U ∪ R := by
      ext p
      simp only [U, R, Set.mem_iUnion, Set.mem_union, Nat.lt_succ_iff, le_iff_lt_or_eq]
      constructor
      · rintro ⟨i, hi | rfl, hp⟩
        · exact Or.inl ⟨i, hi, hp⟩
        · exact Or.inr hp
      · rintro (⟨i, hi, hp⟩ | hp)
        · exact ⟨i, Or.inl hi, hp⟩
        · exact ⟨k, Or.inr rfl, hp⟩
    have hfun : Set.indicator (U ∪ R) (fun _ => (1 : ℝ)) =
        fun p => Set.indicator U (fun _ => (1 : ℝ)) p +
          R.indicator (fun _ => (1 : ℝ)) p -
          R.indicator (Set.indicator U (fun _ => (1 : ℝ))) p := by
      ext p
      by_cases h1 : p ∈ U <;> by_cases h2 : p ∈ R <;> simp [h1, h2]
    rw [hunion, hfun]
    exact (ih.add (IsRectLin.rect (hS k) (hT k) 1)).sub (ih.mul_rect (hS k) (hT k))

lemma exists_rectLin_indicator_approx (E : Set (UnitI × UnitI)) (hE : MeasurableSet E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : UnitI × UnitI → ℝ, IsRectLin b ∧
      ∫ p, |E.indicator (fun _ => (1 : ℝ)) p - b p| ∂μ01sq < ε := by
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero]; linarith
  have hopen := hE.exists_isOpen_diff_lt (μ := μ01sq) (measure_lt_top μ01sq E).ne hε2
  rcases hopen with ⟨U, hEU, hUopen, _, hUdiff⟩
  -- Express open set U in UnitI × UnitI as a countable union of rational open rectangles
  let Q := ℚ × ℚ × ℚ × ℚ
  let R1 : Q → Set UnitI := fun q => {x : UnitI | (q.1 : ℝ) < (x : ℝ) ∧ (x : ℝ) < (q.2.1 : ℝ)}
  let R2 : Q → Set UnitI := fun q => {y : UnitI | (q.2.2.1 : ℝ) < (y : ℝ) ∧ (y : ℝ) < (q.2.2.2 : ℝ)}
  have hRopen : ∀ q : Q, IsOpen (R1 q) ∧ IsOpen (R2 q) := fun q =>
    ⟨isOpen_Ioo.preimage continuous_subtype_val, isOpen_Ioo.preimage continuous_subtype_val⟩
  have hQ_surj : ∃ g : ℕ → Q, Function.Surjective g := exists_surjective_nat Q
  rcases hQ_surj with ⟨g, hg⟩
  let S : ℕ → Set UnitI := fun n => open scoped Classical in if R1 (g n) ×ˢ R2 (g n) ⊆ U then R1 (g n) else ∅
  let T : ℕ → Set UnitI := fun n => open scoped Classical in if R1 (g n) ×ˢ R2 (g n) ⊆ U then R2 (g n) else ∅
  have hST : ∀ n, IsOpen (S n) ∧ IsOpen (T n) := by
    classical
    intro n
    dsimp [S, T]
    split_ifs
    · exact hRopen (g n)
    · exact ⟨isOpen_empty, isOpen_empty⟩
  have hUunion : U = ⋃ n : ℕ, S n ×ˢ T n := by
    ext ⟨x, y⟩
    simp only [Set.mem_iUnion]
    constructor
    · intro hxy
      rcases Metric.isOpen_iff.mp hUopen (x, y) hxy with ⟨r, hr, hball⟩
      rcases exists_rat_btwn (sub_lt_self (x : ℝ) hr) with ⟨q1, hq1a, hq1b⟩
      rcases exists_rat_btwn (lt_add_of_pos_right (x : ℝ) hr) with ⟨q2, hq2a, hq2b⟩
      rcases exists_rat_btwn (sub_lt_self (y : ℝ) hr) with ⟨q3, hq3a, hq3b⟩
      rcases exists_rat_btwn (lt_add_of_pos_right (y : ℝ) hr) with ⟨q4, hq4a, hq4b⟩
      set q : Q := (q1, q2, q3, q4)
      have hsub : R1 q ×ˢ R2 q ⊆ U := by
        rintro ⟨x', y'⟩ ⟨hx', hy'⟩
        apply hball
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        constructor
        · rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
          constructor <;> linarith [hx'.1, hx'.2]
        · rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
          constructor <;> linarith [hy'.1, hy'.2]
      rcases hg q with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      classical
      dsimp [S, T]
      rw [hn, if_pos hsub, if_pos hsub]
      exact ⟨⟨hq1b, hq2a⟩, ⟨hq3b, hq4a⟩⟩
    · rintro ⟨n, hn⟩
      classical
      dsimp [S, T] at hn
      split_ifs at hn with hsub
      · exact hsub hn
      · simp at hn
  have htend : Tendsto (fun N : ℕ => μ01sq (⋃ i < N, S i ×ˢ T i)) atTop (nhds (μ01sq U)) := by
    have hmono : Monotone (fun N : ℕ => ⋃ i < N, S i ×ˢ T i) := by
      intro a b hab p hp
      simp only [Set.mem_iUnion] at hp ⊢
      rcases hp with ⟨i, hi, hp⟩
      exact ⟨i, hi.trans_le hab, hp⟩
    have hU2 : U = ⋃ N : ℕ, (⋃ i < N, S i ×ˢ T i) := by
      rw [hUunion]
      ext p
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩; exact ⟨n + 1, n, Nat.lt_succ_self n, hn⟩
      · rintro ⟨N, i, _, hi⟩; exact ⟨i, hi⟩
    rw [hU2]
    exact tendsto_measure_iUnion_atTop hmono
  have hfinU : μ01sq U ≠ ⊤ := (measure_lt_top μ01sq U).ne
  have hdiff_tend : Tendsto (fun N : ℕ => (μ01sq U).toReal - (μ01sq (⋃ i < N, S i ×ˢ T i)).toReal)
      atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => (μ01sq (⋃ i < N, S i ×ˢ T i)).toReal)
        atTop (nhds (μ01sq U).toReal) :=
      (ENNReal.continuousAt_toReal hfinU).tendsto.comp htend
    have h2 := (tendsto_const_nhds (x := (μ01sq U).toReal)).sub h1
    rwa [sub_self] at h2
  have hmem : Set.Iio (ε / 2) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by linarith)
  rcases (hdiff_tend.eventually hmem).exists with ⟨N, hN⟩
  set V := ⋃ i < N, S i ×ˢ T i
  have hVU : V ⊆ U := by
    rw [hUunion]
    intro p hp
    simp only [V, Set.mem_iUnion] at hp ⊢
    rcases hp with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  have hVmeas : MeasurableSet V :=
    MeasurableSet.biUnion (Set.to_countable _) (fun i _ => (hST i).1.measurableSet.prod (hST i).2.measurableSet)
  have hrect : IsRectLin (V.indicator (fun _ => (1 : ℝ))) :=
    IsRectLin.finUnion_rect N S T (fun i => (hST i).1.measurableSet) (fun i => (hST i).2.measurableSet)
  refine ⟨V.indicator (fun _ => (1 : ℝ)), hrect, ?_⟩
  have hpw : ∀ p, |E.indicator (fun _ => (1 : ℝ)) p - V.indicator (fun _ => (1 : ℝ)) p| ≤
      (U \ E).indicator (fun _ => (1 : ℝ)) p + (U \ V).indicator (fun _ => (1 : ℝ)) p := by
    intro p
    by_cases h1 : p ∈ E <;> by_cases h2 : p ∈ V
    · simp [h1, h2]
    · have hpU : p ∈ U := hEU h1
      simp [h1, h2, hpU]
    · have hpU : p ∈ U := hVU h2
      simp [h1, h2, hpU]
    · simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_self, abs_zero]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hi1 : Integrable (fun p => |E.indicator (fun _ => (1 : ℝ)) p - V.indicator (fun _ => (1 : ℝ)) p|) μ01sq := by
    have hm1 := ((measurable_const (a := (1 : ℝ))).indicator hE).sub
      ((measurable_const (a := (1 : ℝ))).indicator hVmeas)
    refine Integrable.of_bound hm1.abs.aestronglyMeasurable (2 : ℝ) (Eventually.of_forall ?_)
    intro p
    rw [Real.norm_eq_abs, abs_abs]
    by_cases h1 : p ∈ E <;> by_cases h2 : p ∈ V <;> simp [h1, h2] <;> norm_num
  have hi2 : Integrable ((U \ E).indicator (fun _ => (1 : ℝ))) μ01sq :=
    (integrable_const (1 : ℝ)).indicator (hUopen.measurableSet.diff hE)
  have hi3 : Integrable ((U \ V).indicator (fun _ => (1 : ℝ))) μ01sq :=
    (integrable_const (1 : ℝ)).indicator (hUopen.measurableSet.diff hVmeas)
  calc ∫ p, |E.indicator (fun _ => (1 : ℝ)) p - V.indicator (fun _ => (1 : ℝ)) p| ∂μ01sq
      ≤ ∫ p, ((U \ E).indicator (fun _ => (1 : ℝ)) p + (U \ V).indicator (fun _ => (1 : ℝ)) p) ∂μ01sq :=
        integral_mono hi1 (hi2.add hi3) hpw
    _ = (μ01sq (U \ E)).toReal + (μ01sq (U \ V)).toReal := by
        rw [integral_add hi2 hi3,
            integral_indicator_const (1 : ℝ) (hUopen.measurableSet.diff hE),
            integral_indicator_const (1 : ℝ) (hUopen.measurableSet.diff hVmeas)]
        simp [Measure.real]
    _ < ε / 2 + ε / 2 := by
        apply add_lt_add
        · have hlt := (ENNReal.toReal_lt_toReal (measure_lt_top μ01sq (U \ E)).ne ENNReal.ofReal_ne_top).mpr hUdiff
          rwa [ENNReal.toReal_ofReal (by linarith)] at hlt
        · rw [measure_diff hVU hVmeas.nullMeasurableSet (measure_lt_top μ01sq V).ne,
              ENNReal.toReal_sub_of_le (measure_mono hVU) hfinU]
          exact hN
    _ = ε := add_halves ε

lemma integrable_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using integrable_zero α ℝ μ
  | @insert a t ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma integral_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha,
        integral_add (hf a (Finset.mem_insert_self a t))
          (integrable_sum_aux t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma exists_rectLin_approx {a : UnitI × UnitI → ℝ} (ha : Measurable a)
    {M : ℝ} (hM : ∀ p, |a p| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : UnitI × UnitI → ℝ, IsRectLin b ∧ ∫ p, |a p - b p| ∂μ01sq < ε := by
  have ha_int : Integrable a μ01sq :=
    Integrable.of_bound ha.aestronglyMeasurable M
      (Eventually.of_forall (fun p => by simpa [Real.norm_eq_abs] using hM p))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩))
  -- Partition [-M, M] into N equal slices of width hstep < ε / 2
  set N : ℕ := Nat.floor (4 * (M + 1) / ε) + 1
  have hNpos : 0 < N := Nat.succ_pos _
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  set step : ℝ := 2 * (M + 1) / N
  have hstep_pos : 0 < step := by positivity
  have hstep_lt : step < ε / 2 := by
    have h1 : 4 * (M + 1) / ε < (N : ℝ) := by
      simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (4 * (M + 1) / ε)
    rw [div_lt_iff₀ hε] at h1
    dsimp [step]
    rw [div_lt_iff₀ hNreal]
    linarith
  let E : Fin N → Set (UnitI × UnitI) := fun k =>
    {p | -(M + 1) + (k : ℝ) * step ≤ a p ∧ a p < -(M + 1) + ((k : ℕ) + 1 : ℝ) * step}
  have hEm : ∀ k : Fin N, MeasurableSet (E k) := by
    intro k
    exact (measurableSet_le measurable_const ha).inter (measurableSet_lt ha measurable_const)
  let c : Fin N → ℝ := fun k => -(M + 1) + (k : ℝ) * step
  let s : UnitI × UnitI → ℝ := fun p => ∑ k : Fin N, c k * (E k).indicator (fun _ => (1 : ℝ)) p
  have hs_int : Integrable s μ01sq :=
    integrable_sum_aux Finset.univ (fun k p => c k * (E k).indicator (fun _ => (1 : ℝ)) p)
      (fun k _ => ((integrable_const (1 : ℝ)).indicator (hEm k)).const_mul (c k))
  have hs_approx : ∀ p, |a p - s p| ≤ step := by
    intro p
    have ha_lo : -(M + 1) ≤ a p := by linarith [(abs_le.mp (hM p)).1]
    have ha_hi : a p < M + 1 := by linarith [(abs_le.mp (hM p)).2]
    set idx_real := (a p + (M + 1)) / step
    have hidx0 : 0 ≤ idx_real := div_nonneg (by linarith) hstep_pos.le
    have hidxN : idx_real < (N : ℝ) := by
      dsimp [idx_real, step]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1) / N)]
      have : (N : ℝ) * (2 * (M + 1) / N) = 2 * (M + 1) := by field_simp [hNreal.ne']
      linarith
    set k0 : ℕ := Nat.floor idx_real
    have hk0_lt : k0 < N := by
      rw [← Nat.cast_lt (α := ℝ)]
      exact (Nat.floor_le hidx0).trans_lt hidxN
    let kf : Fin N := ⟨k0, hk0_lt⟩
    have hmem_kf : p ∈ E kf := by
      dsimp [E, kf]
      have h1 : (k0 : ℝ) ≤ idx_real := Nat.floor_le hidx0
      have h2 : idx_real < (k0 : ℝ) + 1 := Nat.lt_floor_add_one idx_real
      dsimp [idx_real] at h1 h2
      rw [le_div_iff₀ hstep_pos] at h1
      rw [div_lt_iff₀ hstep_pos] at h2
      exact ⟨by linarith, by linarith⟩
    have huniq : ∀ k : Fin N, k ≠ kf → p ∉ E k := by
      intro k hne hmem
      have h1 : (k : ℕ) < k0 ∨ k0 < (k : ℕ) := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      rcases h1 with hlt | hgt
      · have hle : ((k : ℕ) + 1 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have : ((k : ℕ) + 1 : ℝ) * step ≤ (k0 : ℝ) * step := mul_le_mul_of_nonneg_right hle hstep_pos.le
        linarith [hmem.2, hmem_kf.1]
      · have hle : ((k0 : ℕ) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have : ((k0 : ℕ) + 1 : ℝ) * step ≤ (k : ℝ) * step := mul_le_mul_of_nonneg_right hle hstep_pos.le
        linarith [hmem.1, hmem_kf.2]
    have hsp : s p = c kf := by
      dsimp [s]
      rw [Finset.sum_eq_single kf]
      · simp [hmem_kf]
      · intro k _ hne; simp [Set.indicator_of_notMem (huniq k hne)]
      · intro hnot; exact absurd (Finset.mem_univ kf) hnot
    rw [hsp, abs_of_nonneg (sub_nonneg.mpr hmem_kf.1)]
    have hlt := hmem_kf.2
    change a p - (-(M + 1) + (k0 : ℝ) * step) ≤ step
    linarith
  have hs_L1 : ∫ p, |a p - s p| ∂μ01sq ≤ step := by
    calc ∫ p, |a p - s p| ∂μ01sq
        ≤ ∫ _p, step ∂μ01sq :=
          integral_mono (ha_int.sub hs_int).abs (integrable_const _) hs_approx
      _ = step := by simp
  have hchoose : ∀ k : Fin N, ∃ bk : UnitI × UnitI → ℝ, IsRectLin bk ∧
      ∫ p, |(E k).indicator (fun _ => (1 : ℝ)) p - bk p| ∂μ01sq <
        ε / (2 * (N : ℝ) * (|c k| + 1)) := by
    intro k
    exact exists_rectLin_indicator_approx (E k) (hEm k) (by positivity)
  choose B hB using hchoose
  let b : UnitI × UnitI → ℝ := fun p => ∑ k : Fin N, c k * B k p
  have hb_rect : IsRectLin b := by
    have : ∀ (t : Finset (Fin N)), IsRectLin (fun p => ∑ k ∈ t, c k * B k p) := by
      intro t
      classical
      induction t using Finset.induction with
      | empty => simpa using IsRectLin.zero
      | @insert k t hk ih =>
        have heq : (fun p => ∑ j ∈ insert k t, c j * B j p) =
            fun p => c k * B k p + ∑ j ∈ t, c j * B j p := by
          ext p; rw [Finset.sum_insert hk]
        rw [heq]
        exact ((hB k).1.smul (c k)).add ih
    exact this Finset.univ
  have hsb : ∫ p, |s p - b p| ∂μ01sq < ε / 2 := by
    have hpw : ∀ p, |s p - b p| ≤
        ∑ k : Fin N, |c k| * |(E k).indicator (fun _ => (1 : ℝ)) p - B k p| := by
      intro p
      dsimp [s, b]
      rw [← Finset.sum_sub_distrib]
      calc |∑ k : Fin N, (c k * (E k).indicator (fun _ => (1 : ℝ)) p - c k * B k p)|
          ≤ ∑ k : Fin N, |c k * (E k).indicator (fun _ => (1 : ℝ)) p - c k * B k p| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin N, |c k| * |(E k).indicator (fun _ => (1 : ℝ)) p - B k p| := by
            refine Finset.sum_congr rfl (fun k _ => ?_); rw [← mul_sub, abs_mul]
    have hint_term : ∀ k : Fin N,
        Integrable (fun p => |c k| * |(E k).indicator (fun _ => (1 : ℝ)) p - B k p|) μ01sq := by
      intro k
      exact (((integrable_const (1 : ℝ)).indicator (hEm k)).sub (hB k).1.integrable).abs.const_mul |c k|
    calc ∫ p, |s p - b p| ∂μ01sq
        ≤ ∫ p, (∑ k : Fin N, |c k| * |(E k).indicator (fun _ => (1 : ℝ)) p - B k p|) ∂μ01sq :=
          integral_mono (hs_int.sub hb_rect.integrable).abs
            (integrable_sum_aux Finset.univ _ (fun k _ => hint_term k)) hpw
      _ = ∑ k : Fin N, |c k| * ∫ p, |(E k).indicator (fun _ => (1 : ℝ)) p - B k p| ∂μ01sq := by
          rw [integral_sum_aux Finset.univ _ (fun k _ => hint_term k)]
          refine Finset.sum_congr rfl (fun k _ => integral_const_mul _ _)
      _ < ∑ _k : Fin N, (ε / (2 * (N : ℝ))) := by
          apply Finset.sum_lt_sum_of_nonempty
          · rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hNpos⟩⟩
          · intro k _
            have hlt := (hB k).2
            have hypos : 0 < |c k| + 1 := by positivity
            have h1 : |c k| * ∫ p, |(E k).indicator (fun _ => (1 : ℝ)) p - B k p| ∂μ01sq ≤
                |c k| * (ε / (2 * (N : ℝ) * (|c k| + 1))) :=
              mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)
            have h2 : |c k| * (ε / (2 * (N : ℝ) * (|c k| + 1))) < ε / (2 * (N : ℝ)) := by
              have hfrac : |c k| / (|c k| + 1) < 1 := (div_lt_one hypos).mpr (by linarith)
              have hpos2 : 0 < ε / (2 * (N : ℝ)) := by positivity
              calc |c k| * (ε / (2 * (N : ℝ) * (|c k| + 1)))
                  = (|c k| / (|c k| + 1)) * (ε / (2 * (N : ℝ))) := by
                    field_simp [hypos.ne', hNreal.ne']
                _ < 1 * (ε / (2 * (N : ℝ))) := mul_lt_mul_of_pos_right hfrac hpos2
                _ = ε / (2 * (N : ℝ)) := one_mul _
            exact h1.trans_lt h2
      _ = ε / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hNreal.ne']
  refine ⟨b, hb_rect, ?_⟩
  have has_lt : ∫ p, |a p - s p| ∂μ01sq < ε / 2 := by
    have hle : ∫ p, |a p - s p| ∂μ01sq ≤ step := hs_L1
    exact hle.trans_lt hstep_lt
  calc ∫ p, |a p - b p| ∂μ01sq
      ≤ ∫ p, (|a p - s p| + |s p - b p|) ∂μ01sq := by
        refine integral_mono (ha_int.sub hb_rect.integrable).abs
          ((ha_int.sub hs_int).abs.add (hs_int.sub hb_rect.integrable).abs) ?_
        intro p
        change |a p - b p| ≤ |a p - s p| + |s p - b p|
        have : a p - b p = (a p - s p) + (s p - b p) := by ring
        rw [this]; exact abs_add_le _ _
    _ = (∫ p, |a p - s p| ∂μ01sq) + (∫ p, |s p - b p| ∂μ01sq) :=
        integral_add (ha_int.sub hs_int).abs (hs_int.sub hb_rect.integrable).abs
    _ < ε / 2 + ε / 2 := add_lt_add has_lt hsb
    _ = ε := add_halves ε

lemma ipGraphon_cutDist_lsc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h : Graphon)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : Graphon, cutDist g h < δ → IpGraphon p h - ε < IpGraphon p g := by
  let aM : ℕ → UnitI × UnitI → ℝ := fun M z =>
    if h.toFun z = 0 then -(M : ℝ)
    else if h.toFun z = 1 then (M : ℝ)
    else max (-(M : ℝ)) (min (M : ℝ) (Real.log (h.toFun z * (1 - p) / (p * (1 - h.toFun z)))))
  let Φ : ℝ → ℝ → ℝ := fun u a => (1 / 2 : ℝ) * (a * u - Real.log (p * Real.exp a + (1 - p)))
  have hΦ_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ a : ℝ, Φ u a ≤ ipScalar p u :=
    fun u hu a => ipScalar_dual_le hp0 hp1 hu.1 hu.2 a
  have hΦ_tend : ∀ z, Tendsto (fun M : ℕ => Φ (h.toFun z) (aM M z)) atTop
      (nhds (ipScalar p (h.toFun z))) := by
    intro z
    set u := h.toFun z
    change Tendsto (fun M : ℕ => Φ u (aM M z)) atTop (nhds (ipScalar p u))
    by_cases hu0 : u = 0
    · have hfz0 : h.toFun z = 0 := hu0
      have heq : ∀ M : ℕ, Φ u (aM M z) = -(1 / 2 : ℝ) * Real.log (p * Real.exp (-(M : ℝ)) + (1 - p)) := by
        intro M; simp [Φ, aM, u, hfz0]
      simp_rw [heq, hu0, ipScalar_zero]
      have h1 : Tendsto (fun M : ℕ => p * Real.exp (-(M : ℝ)) + (1 - p)) atTop (nhds (1 - p)) := by
        have hexp : Tendsto (fun M : ℕ => Real.exp (-(M : ℝ))) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        simpa using (hexp.const_mul p).add tendsto_const_nhds
      have h2 := ((Real.continuousAt_log (sub_pos.mpr hp1).ne').tendsto.comp h1).const_mul (-(1 / 2 : ℝ))
      have hlim : -(1 / 2 : ℝ) * Real.log (1 - p) = (1 / 2 : ℝ) * Real.log (1 / (1 - p)) := by
        rw [Real.log_div one_ne_zero (sub_pos.mpr hp1).ne', Real.log_one]; ring
      rw [← hlim]
      exact h2
    · by_cases hu1 : u = 1
      · have hfz0 : h.toFun z ≠ 0 := hu0
        have hfz1 : h.toFun z = 1 := hu1
        have heq : ∀ M : ℕ, Φ u (aM M z) =
            -(1 / 2 : ℝ) * Real.log (p + (1 - p) * Real.exp (-(M : ℝ))) := by
          intro M
          have haM : aM M z = (M : ℝ) := by dsimp [aM]; rw [if_neg hfz0, if_pos hfz1]
          rw [haM, hu1]
          dsimp [Φ]
          rw [mul_one]
          have hpos2 : 0 < p + (1 - p) * Real.exp (-(M : ℝ)) := by positivity [sub_pos.mpr hp1]
          have hfac : p * Real.exp (M : ℝ) + (1 - p) =
              Real.exp (M : ℝ) * (p + (1 - p) * Real.exp (-(M : ℝ))) := by
            have hinv : Real.exp (M : ℝ) * Real.exp (-(M : ℝ)) = 1 := by
              rw [← Real.exp_add]; simp
            calc p * Real.exp (M : ℝ) + (1 - p)
                = p * Real.exp (M : ℝ) + (1 - p) * (Real.exp (M : ℝ) * Real.exp (-(M : ℝ))) := by
                  rw [hinv, mul_one]
              _ = Real.exp (M : ℝ) * (p + (1 - p) * Real.exp (-(M : ℝ))) := by ring
          rw [hfac, Real.log_mul (Real.exp_pos _).ne' hpos2.ne', Real.log_exp]
          ring
        simp_rw [heq, hu1, ipScalar_one]
        have h1 : Tendsto (fun M : ℕ => p + (1 - p) * Real.exp (-(M : ℝ))) atTop (nhds p) := by
          have hexp : Tendsto (fun M : ℕ => Real.exp (-(M : ℝ))) atTop (nhds 0) :=
            Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.add (hexp.const_mul (1 - p))
        have h2 := ((Real.continuousAt_log hp0.ne').tendsto.comp h1).const_mul (-(1 / 2 : ℝ))
        have hlim : -(1 / 2 : ℝ) * Real.log p = (1 / 2 : ℝ) * Real.log (1 / p) := by
          rw [Real.log_div one_ne_zero hp0.ne', Real.log_one]; ring
        rw [← hlim]
        exact h2
      · set aStar := Real.log (u * (1 - p) / (p * (1 - u)))
        have hu0' : 0 < u := lt_of_le_of_ne (h.nonneg z) (Ne.symm hu0)
        have hu1' : u < 1 := lt_of_le_of_ne (h.le_one z) hu1
        have hev : ∀ᶠ M : ℕ in atTop, Φ u (aM M z) = ipScalar p u := by
          filter_upwards [eventually_ge_atTop (Nat.ceil |aStar|)] with M hM
          have hle : |aStar| ≤ (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
          have hlo : -(M : ℝ) ≤ aStar := by linarith [abs_le.mp hle]
          have hhi : aStar ≤ (M : ℝ) := (abs_le.mp hle).2
          have haM : aM M z = aStar := by
            simp only [aM, u, hu0, hu1, ↓reduceIte, aStar]
            rw [min_eq_right hhi, max_eq_right hlo]
          rw [haM]
          dsimp [Φ]
          have hexp : Real.exp aStar = u * (1 - p) / (p * (1 - u)) :=
            Real.exp_log (div_pos (mul_pos hu0' (sub_pos.mpr hp1)) (mul_pos hp0 (sub_pos.mpr hu1')))
          have hsum : p * Real.exp aStar + (1 - p) = (1 - p) / (1 - u) := by
            rw [hexp]; field_simp [hp0.ne', (sub_pos.mpr hu1').ne']; ring
          rw [hsum, ipScalar_eq_raw]
          rw [Real.log_div (sub_pos.mpr hp1).ne' (sub_pos.mpr hu1').ne',
              Real.log_div hu0'.ne' hp0.ne',
              Real.log_div (sub_pos.mpr hu1').ne' (sub_pos.mpr hp1).ne']
          have haS : aStar = Real.log u + Real.log (1 - p) - Real.log p - Real.log (1 - u) := by
            dsimp [aStar]
            rw [Real.log_div (mul_pos hu0' (sub_pos.mpr hp1)).ne' (mul_pos hp0 (sub_pos.mpr hu1')).ne',
                Real.log_mul hu0'.ne' (sub_pos.mpr hp1).ne',
                Real.log_mul hp0.ne' (sub_pos.mpr hu1').ne']
            ring
          rw [haS]; ring
        exact tendsto_const_nhds.congr' (hev.mono fun _ hx => hx.symm)
  have hΦ_meas : ∀ M : ℕ, Measurable (aM M) := by
    intro M
    have hm3 : Measurable (fun z => Real.log (h.toFun z * (1 - p) / (p * (1 - h.toFun z)))) := by
      have hf := h.measurable
      fun_prop
    exact Measurable.ite (measurableSet_eq_fun h.measurable measurable_const) measurable_const
      (Measurable.ite (measurableSet_eq_fun h.measurable measurable_const) measurable_const
        (measurable_const.max (measurable_const.min hm3)))
  have hΦ_bound : ∀ M : ℕ, ∀ z, |Φ (h.toFun z) (aM M z)| ≤
      max (ipScalar p 0) (ipScalar p 1) + (1 / 2 : ℝ) * Real.log (1 / min p (1 - p)) + 1 := by
    intro M z
    have hupper : Φ (h.toFun z) (aM M z) ≤ max (ipScalar p 0) (ipScalar p 1) := by
      have h1 := hΦ_le (h.toFun z) ⟨h.nonneg z, h.le_one z⟩ (aM M z)
      rcases ipScalar_bounded hp0 hp1 with ⟨_, _, _⟩
      have hconv := ipScalar_convexOn hp0 hp1
      have h2 := hconv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (sub_nonneg.mpr (h.le_one z)) (h.nonneg z) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h2
      have h3 : (1 - h.toFun z) * ipScalar p 0 + h.toFun z * ipScalar p 1 ≤
          max (ipScalar p 0) (ipScalar p 1) := by
        calc (1 - h.toFun z) * ipScalar p 0 + h.toFun z * ipScalar p 1
            ≤ (1 - h.toFun z) * max (ipScalar p 0) (ipScalar p 1) +
              h.toFun z * max (ipScalar p 0) (ipScalar p 1) :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr (h.le_one z)))
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (h.nonneg z))
          _ = max (ipScalar p 0) (ipScalar p 1) := by ring
      exact h1.trans (h2.trans h3)
    have hlower : 0 ≤ Φ (h.toFun z) (aM M z) := by
      have h0 : Φ (h.toFun z) 0 = 0 := by simp [Φ]
      set u := h.toFun z
      have hderiv_Φ : ∀ a : ℝ,
          HasDerivAt (fun s => Φ u s) ((1 / 2 : ℝ) * (u - p * Real.exp a / (p * Real.exp a + (1 - p)))) a := by
        intro a
        have hden : 0 < p * Real.exp a + (1 - p) := by positivity [sub_pos.mpr hp1]
        have h1 : HasDerivAt (fun s : ℝ => s * u) u a := by
          refine ((hasDerivAt_id' a).mul_const u).congr_deriv ?_; ring
        have h2 : HasDerivAt (fun s : ℝ => p * Real.exp s + (1 - p)) (p * Real.exp a) a := by
          refine (((Real.hasDerivAt_exp a).const_mul p).add_const (1 - p)).congr_deriv ?_; ring
        exact (h1.sub (h2.log hden.ne')).const_mul (1 / 2 : ℝ)
      by_cases hu0 : u = 0
      · have hfz0 : h.toFun z = 0 := hu0
        have haM : aM M z = -(M : ℝ) := by dsimp [aM]; rw [if_pos hfz0]
        rw [haM, hu0]
        dsimp [Φ]
        rw [mul_zero, zero_sub]
        have hle1 : p * Real.exp (-(M : ℝ)) + (1 - p) ≤ 1 := by
          have : Real.exp (-(M : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) M])
          nlinarith
        have hlog : Real.log (p * Real.exp (-(M : ℝ)) + (1 - p)) ≤ 0 :=
          Real.log_nonpos (by positivity [sub_pos.mpr hp1]) hle1
        linarith
      · by_cases hu1 : u = 1
        · have hfz0 : h.toFun z ≠ 0 := hu0
          have hfz1 : h.toFun z = 1 := hu1
          have haM : aM M z = (M : ℝ) := by dsimp [aM]; rw [if_neg hfz0, if_pos hfz1]
          rw [haM, hu1]
          dsimp [Φ]
          rw [mul_one]
          have hle1 : p + (1 - p) * Real.exp (-(M : ℝ)) ≤ 1 := by
            have : Real.exp (-(M : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) M])
            nlinarith [sub_pos.mpr hp1]
          have hpos2 : 0 < p + (1 - p) * Real.exp (-(M : ℝ)) := by positivity [sub_pos.mpr hp1]
          have hfac : p * Real.exp (M : ℝ) + (1 - p) =
              Real.exp (M : ℝ) * (p + (1 - p) * Real.exp (-(M : ℝ))) := by
            have hinv : Real.exp (M : ℝ) * Real.exp (-(M : ℝ)) = 1 := by
              rw [← Real.exp_add]; simp
            calc p * Real.exp (M : ℝ) + (1 - p)
                = p * Real.exp (M : ℝ) + (1 - p) * (Real.exp (M : ℝ) * Real.exp (-(M : ℝ))) := by
                  rw [hinv, mul_one]
              _ = Real.exp (M : ℝ) * (p + (1 - p) * Real.exp (-(M : ℝ))) := by ring
          rw [hfac, Real.log_mul (Real.exp_pos _).ne' hpos2.ne', Real.log_exp]
          have hlog : Real.log (p + (1 - p) * Real.exp (-(M : ℝ))) ≤ 0 :=
            Real.log_nonpos hpos2.le hle1
          linarith
        · set aStar := Real.log (u * (1 - p) / (p * (1 - u)))
          have hu0' : 0 < u := lt_of_le_of_ne (h.nonneg z) (Ne.symm hu0)
          have hu1' : u < 1 := lt_of_le_of_ne (h.le_one z) hu1
          have hexpStar : Real.exp aStar = u * (1 - p) / (p * (1 - u)) :=
            Real.exp_log (div_pos (mul_pos hu0' (sub_pos.mpr hp1)) (mul_pos hp0 (sub_pos.mpr hu1')))
          set aVal := max (-(M : ℝ)) (min (M : ℝ) aStar)
          have haM_eq : aM M z = aVal := by simp [aM, u, hu0, hu1, aVal, aStar]
          rw [haM_eq]
          have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
          have hcontΦ : Continuous (fun s => Φ u s) :=
            continuous_iff_continuousAt.mpr (fun s => (hderiv_Φ s).continuousAt)
          by_cases hpos : 0 ≤ aStar
          · have ha0 : 0 ≤ aVal := le_max_of_le_right (le_min hM0 hpos)
            have haS : aVal ≤ aStar := max_le (by linarith) (min_le_right _ _)
            have hinc : MonotoneOn (fun s => Φ u s) (Set.Icc 0 aStar) := by
              apply monotoneOn_of_deriv_nonneg (convex_Icc 0 aStar)
              · exact hcontΦ.continuousOn
              · exact fun s _ => (hderiv_Φ s).differentiableAt.differentiableWithinAt
              · intro s hs
                rw [interior_Icc] at hs
                rw [(hderiv_Φ s).deriv]
                apply mul_nonneg (by norm_num)
                have hden : 0 < p * Real.exp s + (1 - p) := by positivity [sub_pos.mpr hp1]
                rw [sub_nonneg, div_le_iff₀ hden]
                have hex : Real.exp s ≤ Real.exp aStar := Real.exp_le_exp.mpr hs.2.le
                rw [hexpStar] at hex
                have h1 : p * Real.exp s * (1 - u) ≤ u * (1 - p) := by
                  have hmul := mul_le_mul_of_nonneg_left hex (mul_pos hp0 (sub_pos.mpr hu1')).le
                  have halg : p * (1 - u) * (u * (1 - p) / (p * (1 - u))) = u * (1 - p) := by
                    field_simp [hp0.ne', (sub_pos.mpr hu1').ne']
                  linarith
                linarith
            simpa [h0] using hinc ⟨le_rfl, hpos⟩ ⟨ha0, haS⟩ ha0
          · push_neg at hpos
            have ha0 : aVal ≤ 0 := max_le (by linarith) ((min_le_right _ _).trans hpos.le)
            have haS : aStar ≤ aVal := le_max_of_le_right (le_min (by linarith) le_rfl)
            have hanti : AntitoneOn (fun s => Φ u s) (Set.Icc aStar 0) := by
              apply antitoneOn_of_deriv_nonpos (convex_Icc aStar 0)
              · exact hcontΦ.continuousOn
              · exact fun s _ => (hderiv_Φ s).differentiableAt.differentiableWithinAt
              · intro s hs
                rw [interior_Icc] at hs
                rw [(hderiv_Φ s).deriv]
                apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
                have hden : 0 < p * Real.exp s + (1 - p) := by positivity [sub_pos.mpr hp1]
                rw [sub_nonpos, le_div_iff₀ hden]
                have hex : Real.exp aStar ≤ Real.exp s := Real.exp_le_exp.mpr hs.1.le
                rw [hexpStar] at hex
                have h1 : u * (1 - p) ≤ p * Real.exp s * (1 - u) := by
                  have hmul := mul_le_mul_of_nonneg_left hex (mul_pos hp0 (sub_pos.mpr hu1')).le
                  have halg : p * (1 - u) * (u * (1 - p) / (p * (1 - u))) = u * (1 - p) := by
                    field_simp [hp0.ne', (sub_pos.mpr hu1').ne']
                  linarith
                linarith
            simpa [h0] using hanti ⟨haS, ha0⟩ ⟨hpos.le, le_rfl⟩ ha0
    rw [abs_of_nonneg hlower]
    have hlognn : 0 ≤ Real.log (1 / min p (1 - p)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (lt_min hp0 (sub_pos.mpr hp1))]
      linarith [min_le_left p (1 - p)]
    linarith
  have hdom : Tendsto (fun M : ℕ => ∫ z, Φ (h.toFun z) (aM M z) ∂μ01sq) atTop
      (nhds (IpGraphon p h)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => max (ipScalar p 0) (ipScalar p 1) + (1 / 2 : ℝ) * Real.log (1 / min p (1 - p)) + 1)
      (fun M => ?_) (integrable_const _) (fun M => Eventually.of_forall (fun z => by
        rw [Real.norm_eq_abs]; exact hΦ_bound M z)) (Eventually.of_forall hΦ_tend)
    have h1 : Measurable (fun z => Φ (h.toFun z) (aM M z)) := by
      have hma := hΦ_meas M
      have hmh := h.measurable
      have hpos : ∀ z, p * Real.exp (aM M z) + (1 - p) ≠ 0 :=
        fun z => (by positivity [sub_pos.mpr hp1] : 0 < p * Real.exp (aM M z) + (1 - p)).ne'
      dsimp [Φ]
      exact (measurable_const.mul ((hma.mul hmh).sub
        (Real.measurable_log.comp ((measurable_const.mul (Real.measurable_exp.comp hma)).add measurable_const))))
    exact h1.aestronglyMeasurable
  have hmem : Set.Ioi (IpGraphon p h - ε / 3) ∈ nhds (IpGraphon p h) :=
    Ioi_mem_nhds (by linarith)
  rcases (hdom.eventually hmem).exists with ⟨M, hM_approx⟩
  have haM_bdd : ∀ z, |aM M z| ≤ (M : ℝ) := by
    intro z
    dsimp [aM]
    split_ifs
    · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M)]
    · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M)]
    · rw [abs_le]
      constructor
      · exact le_max_left _ _
      · exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)
  rcases exists_rectLin_approx (hΦ_meas M) haM_bdd (ε := 2 * ε / 3) (by linarith) with ⟨b, hb_rect, hb_approx⟩
  obtain ⟨l, hl, hbfun⟩ := hb_rect
  have hb_isRect : IsRectLin b := ⟨l, hl, hbfun⟩
  set L : ℝ := (l.map (fun x => |x.1|)).sum
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    clear hbfun hl hb_isRect
    induction l with
    | nil => simp
    | cons x xs ih => simp [add_nonneg (abs_nonneg x.1) ih]
  refine ⟨ε / (3 * (L + 1)), by positivity, fun g hdg => ?_⟩
  have hΦb_int : ∀ f : Graphon, Integrable (fun z => Φ (f.toFun z) (b z)) μ01sq := by
    intro f
    rcases hb_isRect.bounded with ⟨C, hC⟩
    have hm : Measurable (fun z => Φ (f.toFun z) (b z)) := by
      have hmb := hb_isRect.measurable
      have hmf := f.measurable
      dsimp [Φ]
      exact measurable_const.mul ((hmb.mul hmf).sub
        (Real.measurable_log.comp ((measurable_const.mul (Real.measurable_exp.comp hmb)).add measurable_const)))
    refine Integrable.of_bound hm.aestronglyMeasurable ((1 / 2 : ℝ) * C)
      (Eventually.of_forall fun z => ?_)
    have h1 := dual_lipschitz hp0 hp1 (f.nonneg z) (f.le_one z) (a₁ := b z) (a₂ := 0)
    have h0eq : (1 / 2 : ℝ) * (0 * f.toFun z - Real.log (p * Real.exp 0 + (1 - p))) = 0 := by
      have hp1eq : p * 1 + (1 - p) = 1 := by ring
      rw [Real.exp_zero, hp1eq, Real.log_one]; ring
    rw [h0eq, sub_zero, sub_zero] at h1
    rw [Real.norm_eq_abs]
    exact h1.trans (mul_le_mul_of_nonneg_left (hC z) (by norm_num))
  have hΦaM_int : Integrable (fun z => Φ (h.toFun z) (aM M z)) μ01sq := by
    refine Integrable.of_bound ?_ (max (ipScalar p 0) (ipScalar p 1) + (1 / 2 : ℝ) * Real.log (1 / min p (1 - p)) + 1)
      (Eventually.of_forall (fun z => by rw [Real.norm_eq_abs]; exact hΦ_bound M z))
    have hma := hΦ_meas M
    have hmh := h.measurable
    dsimp [Φ]
    exact (measurable_const.mul ((hma.mul hmh).sub
      (Real.measurable_log.comp ((measurable_const.mul (Real.measurable_exp.comp hma)).add measurable_const)))).aestronglyMeasurable
  have hdiff_ab : |∫ z, Φ (h.toFun z) (aM M z) ∂μ01sq - ∫ z, Φ (h.toFun z) (b z) ∂μ01sq| ≤
      (1 / 2 : ℝ) * ∫ z, |aM M z - b z| ∂μ01sq := by
    rw [← integral_sub hΦaM_int (hΦb_int h)]
    calc |∫ z, (Φ (h.toFun z) (aM M z) - Φ (h.toFun z) (b z)) ∂μ01sq|
        ≤ ∫ z, |Φ (h.toFun z) (aM M z) - Φ (h.toFun z) (b z)| ∂μ01sq := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := μ01sq) (fun z => Φ (h.toFun z) (aM M z) - Φ (h.toFun z) (b z))
      _ ≤ ∫ z, (1 / 2 : ℝ) * |aM M z - b z| ∂μ01sq := by
          refine integral_mono (hΦaM_int.sub (hΦb_int h)).abs
            (((Integrable.of_bound (hΦ_meas M).aestronglyMeasurable M
              (Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs] using haM_bdd z))).sub
              hb_isRect.integrable).abs.const_mul (1 / 2 : ℝ)) ?_
          intro z
          exact dual_lipschitz hp0 hp1 (h.nonneg z) (h.le_one z)
      _ = (1 / 2 : ℝ) * ∫ z, |aM M z - b z| ∂μ01sq := integral_const_mul _ _
  have hdiff_hg : |∫ z, Φ (h.toFun z) (b z) ∂μ01sq - ∫ z, Φ (g.toFun z) (b z) ∂μ01sq| ≤
      (1 / 2 : ℝ) * L * cutDist g h := by
    rw [← integral_sub (hΦb_int h) (hΦb_int g)]
    have heq : (fun z => Φ (h.toFun z) (b z) - Φ (g.toFun z) (b z)) =
        fun z => (1 / 2 : ℝ) * (b z * (h.toFun z - g.toFun z)) := by
      ext z; dsimp [Φ]; ring
    rw [heq, integral_const_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hrect_bound : ∀ (ls : List (ℝ × Set UnitI × Set UnitI)),
        (∀ x ∈ ls, MeasurableSet x.2.1 ∧ MeasurableSet x.2.2) →
        |∫ z, (ls.map (fun x => (x.2.1 ×ˢ x.2.2).indicator (fun _ => x.1) z)).sum *
          (h.toFun z - g.toFun z) ∂μ01sq| ≤ (ls.map (fun x => |x.1|)).sum * cutDist g h := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hls
        simp only [List.map_cons, List.sum_cons, add_mul]
        have hx := hls x (by simp)
        have hterm1 : Integrable (fun z => (x.2.1 ×ˢ x.2.2).indicator (fun _ => x.1) z *
            (h.toFun z - g.toFun z)) μ01sq := by
          have h1 : (fun z => (x.2.1 ×ˢ x.2.2).indicator (fun _ => x.1) z * (h.toFun z - g.toFun z)) =
              (x.2.1 ×ˢ x.2.2).indicator (fun z => x.1 * (h.toFun z - g.toFun z)) := by
            ext z; by_cases hz : z ∈ x.2.1 ×ˢ x.2.2 <;> simp [hz]
          rw [h1]
          exact ((h.integrable_sub g).const_mul x.1).indicator (hx.1.prod hx.2)
        have hxs_rect : IsRectLin (fun z => (xs.map (fun y => (y.2.1 ×ˢ y.2.2).indicator (fun _ => y.1) z)).sum) :=
          ⟨xs, fun y hy => hls y (by simp [hy]), fun _ => rfl⟩
        have hterm2 : Integrable (fun z => (xs.map (fun y => (y.2.1 ×ˢ y.2.2).indicator (fun _ => y.1) z)).sum *
            (h.toFun z - g.toFun z)) μ01sq := by
          rcases hxs_rect.bounded with ⟨C, hC⟩
          refine Integrable.of_bound
            (hxs_rect.measurable.mul (h.measurable.sub g.measurable)).aestronglyMeasurable C
            (Eventually.of_forall fun z => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have hhg : |h.toFun z - g.toFun z| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [h.nonneg z, h.le_one z, g.nonneg z, g.le_one z]
          calc |(xs.map (fun y => (y.2.1 ×ˢ y.2.2).indicator (fun _ => y.1) z)).sum| * |h.toFun z - g.toFun z|
              ≤ C * 1 := mul_le_mul (hC z) hhg (abs_nonneg _) ((abs_nonneg _).trans (hC z))
            _ = C := mul_one C
        rw [integral_add hterm1 hterm2]
        calc |∫ z, (x.2.1 ×ˢ x.2.2).indicator (fun _ => x.1) z * (h.toFun z - g.toFun z) ∂μ01sq +
              ∫ z, (xs.map (fun y => (y.2.1 ×ˢ y.2.2).indicator (fun _ => y.1) z)).sum *
                (h.toFun z - g.toFun z) ∂μ01sq|
            ≤ |∫ z, (x.2.1 ×ˢ x.2.2).indicator (fun _ => x.1) z * (h.toFun z - g.toFun z) ∂μ01sq| +
              |∫ z, (xs.map (fun y => (y.2.1 ×ˢ y.2.2).indicator (fun _ => y.1) z)).sum *
                (h.toFun z - g.toFun z) ∂μ01sq| := abs_add_le _ _
          _ ≤ |x.1| * cutDist g h + (xs.map (fun y => |y.1|)).sum * cutDist g h := by
              apply add_le_add _ (ih (fun y hy => hls y (by simp [hy])))
              have h1 : (fun z => (x.2.1 ×ˢ x.2.2).indicator (fun _ => x.1) z * (h.toFun z - g.toFun z)) =
                  (x.2.1 ×ˢ x.2.2).indicator (fun z => x.1 * (h.toFun z - g.toFun z)) := by
                ext z; by_cases hz : z ∈ x.2.1 ×ˢ x.2.2 <;> simp [hz]
              rw [h1, integral_indicator (hx.1.prod hx.2), integral_const_mul, abs_mul, cutDist_symm g h]
              exact mul_le_mul_of_nonneg_left (abs_setIntegral_sub_le_cutDist h g hx.1 hx.2) (abs_nonneg _)
    have hb_eq : (fun z => b z * (h.toFun z - g.toFun z)) =
        fun z => (l.map (fun x => (x.2.1 ×ˢ x.2.2).indicator (fun _ => x.1) z)).sum * (h.toFun z - g.toFun z) := by
      ext z; rw [hbfun z]
    rw [hb_eq]
    have hrb := hrect_bound l hl
    linarith [mul_le_mul_of_nonneg_left hrb (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hle_g : ∫ z, Φ (g.toFun z) (b z) ∂μ01sq ≤ IpGraphon p g :=
    integral_mono (hΦb_int g) (IpGraphon_integrable hp0 hp1 g)
      (fun z => hΦ_le (g.toFun z) ⟨g.nonneg z, g.le_one z⟩ (b z))
  have h3 : (1 / 2 : ℝ) * L * cutDist g h < ε / 3 := by
    have hLlt : L < L + 1 := by linarith
    have h1 : L * cutDist g h ≤ (L + 1) * cutDist g h :=
      mul_le_mul_of_nonneg_right hLlt.le (cutDist_nonneg g h)
    have h2 : (L + 1) * cutDist g h < (L + 1) * (ε / (3 * (L + 1))) :=
      mul_lt_mul_of_pos_left hdg (by positivity)
    have h3' : (L + 1) * (ε / (3 * (L + 1))) = ε / 3 := by
      field_simp [(by positivity : (0 : ℝ) < L + 1).ne']
    linarith [cutDist_nonneg g h]
  have h1' : ∫ z, Φ (h.toFun z) (b z) ∂μ01sq > ∫ z, Φ (h.toFun z) (aM M z) ∂μ01sq - ε / 3 := by
    have := (abs_le.mp hdiff_ab).2
    linarith [hb_approx]
  have h2' : ∫ z, Φ (g.toFun z) (b z) ∂μ01sq > ∫ z, Φ (h.toFun z) (b z) ∂μ01sq - ε / 3 := by
    have := (abs_le.mp hdiff_hg).2
    linarith [h3]
  linarith [show IpGraphon p h - ε / 3 < ∫ z, Φ (h.toFun z) (aM M z) ∂μ01sq from hM_approx]

lemma ipGraphon_cutMetric_lsc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h : Graphon)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : Graphon, cutMetric g h < δ → IpGraphon p h - ε < IpGraphon p g := by
  rcases ipGraphon_cutDist_lsc hp0 hp1 h hε with ⟨δ, hδ, hstep⟩
  refine ⟨δ, hδ, fun g hdg => ?_⟩
  rw [cutMetric_symm] at hdg
  have hex : ∃ r ∈ {r : ℝ | ∃ σ : MPBij, r = cutDist h (g.pullback σ)}, r < δ :=
    exists_lt_of_csInf_lt (cutMetric_set_nonempty h g) hdg
  rcases hex with ⟨r, ⟨σ, rfl⟩, hr⟩
  rw [cutDist_symm] at hr
  have := hstep (g.pullback σ) hr
  rwa [IpGraphon_pullback] at this

lemma IpGraphon_eq_of_cutMetric_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f g : Graphon} (hfg : cutMetric f g = 0) : IpGraphon p f = IpGraphon p g := by
  have hle : ∀ a b : Graphon, cutMetric a b = 0 → IpGraphon p b ≤ IpGraphon p a := by
    intro a b hab
    by_contra hlt
    push_neg at hlt
    rcases ipGraphon_cutMetric_lsc hp0 hp1 b (sub_pos.mpr hlt) with ⟨δ, hδ, hstep⟩
    have := hstep a (by rw [hab]; exact hδ)
    linarith
  exact le_antisymm (hle g f (by rw [cutMetric_symm, hfg])) (hle f g hfg)

lemma IpQuot_mk {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : Graphon) :
    IpQuot p (toQuot f) = IpGraphon p f := by
  dsimp [IpQuot]
  apply IpGraphon_eq_of_cutMetric_zero hp0 hp1
  have h : toQuot (toQuot f).out = toQuot f := Quotient.out_eq (toQuot f)
  have hd : dist (toQuot (toQuot f).out) (toQuot f) = 0 := by rw [h, dist_self]
  rwa [dist_toQuot] at hd

/-- Lemma 2.1: I_p is well defined on W~ and lower semicontinuous under delta_Box. -/
def claim_1 : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    (∀ f g : Graphon, toQuot f = toQuot g → IpGraphon p f = IpGraphon p g) ∧
    LowerSemicontinuous (IpQuot p)

theorem prove_claim_1 : claim_1 := by
  intro p hp0 hp1
  constructor
  · intro f g hfg
    apply IpGraphon_eq_of_cutMetric_zero hp0 hp1
    have hd : dist (toQuot f) (toQuot g) = 0 := by rw [hfg, dist_self]
    rwa [dist_toQuot] at hd
  · rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    rw [Metric.isOpen_iff]
    intro w hw
    simp only [Set.mem_preimage, Set.mem_Ioi] at hw
    rcases ipGraphon_cutMetric_lsc hp0 hp1 w.out (sub_pos.mpr hw) with ⟨δ, hδ, hstep⟩
    refine ⟨δ, hδ, fun v hv => ?_⟩
    simp only [Set.mem_preimage, Set.mem_Ioi]
    have hdist : cutMetric v.out w.out < δ := by
      have h1 : dist (toQuot v.out) (toQuot w.out) = dist v w := by
        rw [toQuot_out v, toQuot_out w]
      rw [← dist_toQuot, h1]
      exact Metric.mem_ball.mp hv
    have := hstep v.out hdist
    dsimp [IpQuot] at *
    linarith

/-- Edge density E(f) = int_{[0,1]^2} f(x,y) dx dy. -/
noncomputable def edgeDensity (f : Graphon) : ℝ :=
  ∫ z, f.toFun z ∂μ01sq

noncomputable def edgeDensityQuot (w : GraphonQuot) : ℝ :=
  edgeDensity w.out

lemma edgeDensity_pullback (f : Graphon) (σ : MPBij) :
    edgeDensity (f.pullback σ) = edgeDensity f :=
  integral_pullback_eq f.toFun σ

lemma abs_edgeDensity_sub_le_cutDist (f g : Graphon) :
    |edgeDensity f - edgeDensity g| ≤ cutDist f g := by
  dsimp [edgeDensity]
  rw [← integral_sub f.integrable g.integrable]
  have h := abs_setIntegral_sub_le_cutDist f g MeasurableSet.univ MeasurableSet.univ
  simpa [Set.univ_prod_univ] using h

lemma abs_edgeDensity_sub_le_cutMetric (f g : Graphon) :
    |edgeDensity f - edgeDensity g| ≤ cutMetric f g := by
  apply le_csInf (cutMetric_set_nonempty f g)
  rintro r ⟨σ, rfl⟩
  rw [← edgeDensity_pullback g σ]
  exact abs_edgeDensity_sub_le_cutDist f (g.pullback σ)

lemma edgeDensityQuot_mk (f : Graphon) : edgeDensityQuot (toQuot f) = edgeDensity f := by
  dsimp [edgeDensityQuot]
  have h : dist (toQuot (toQuot f).out) (toQuot f) = 0 := by
    rw [toQuot_out, dist_self]
  rw [dist_toQuot] at h
  have hle := abs_edgeDensity_sub_le_cutMetric (toQuot f).out f
  rw [h, abs_le] at hle
  linarith

lemma abs_edgeDensityQuot_sub_le_dist (w₁ w₂ : GraphonQuot) :
    |edgeDensityQuot w₁ - edgeDensityQuot w₂| ≤ dist w₁ w₂ := by
  have h : dist (toQuot w₁.out) (toQuot w₂.out) = dist w₁ w₂ := by
    rw [toQuot_out, toQuot_out]
  rw [← h, dist_toQuot]
  exact abs_edgeDensity_sub_le_cutMetric w₁.out w₂.out

lemma continuous_edgeDensityQuot : Continuous edgeDensityQuot := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) (fun w₁ w₂ => ?_)).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact abs_edgeDensityQuot_sub_le_dist w₁ w₂

/-- Constant graphon c in [0,1]. -/
def constGraphon (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : Graphon where
  toFun := fun _ => c
  measurable := measurable_const
  symm := fun _ _ => rfl
  nonneg := fun _ => hc0
  le_one := fun _ => hc1

lemma edgeDensity_const (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    edgeDensity (constGraphon c hc0 hc1) = c := by
  simp [edgeDensity, constGraphon]

lemma IpGraphon_const (p c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IpGraphon p (constGraphon c hc0 hc1) = ipScalar p c := by
  simp [IpGraphon, constGraphon]

/-- Graphon f^G associated to a finite simple graph G on Fin n (eq. 1.4). -/
noncomputable def graphToGraphon {n : ℕ} (G : SimpleGraph (Fin n)) : Graphon where
  toFun := fun p =>
    open scoped Classical in
    if ∃ i j : Fin n,
        (i : ℝ) / n < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / n ∧
        (j : ℝ) / n < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ ((j : ℕ) + 1 : ℝ) / n ∧
        G.Adj i j
    then 1 else 0
  measurable := by
    classical
    have hset : {p : UnitI × UnitI | ∃ i j : Fin n,
        (i : ℝ) / n < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / n ∧
        (j : ℝ) / n < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ ((j : ℕ) + 1 : ℝ) / n ∧
        G.Adj i j} =
        ⋃ (i : Fin n) (j : Fin n) (_ : G.Adj i j),
          ({x : UnitI | (i : ℝ) / n < (x : ℝ) ∧ (x : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / n} ×ˢ
           {y : UnitI | (j : ℝ) / n < (y : ℝ) ∧ (y : ℝ) ≤ ((j : ℕ) + 1 : ℝ) / n}) := by
      ext ⟨x, y⟩
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, j, h1, h2, h3, h4, hadj⟩
        exact ⟨i, j, hadj, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
      · rintro ⟨i, j, hadj, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨i, j, h1, h2, h3, h4, hadj⟩
    have hm : MeasurableSet {p : UnitI × UnitI | ∃ i j : Fin n,
        (i : ℝ) / n < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / n ∧
        (j : ℝ) / n < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ ((j : ℕ) + 1 : ℝ) / n ∧
        G.Adj i j} := by
      rw [hset]
      refine MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => ?_)))
      exact (measurableSet_Ioc.preimage measurable_subtype_coe).prod
        (measurableSet_Ioc.preimage measurable_subtype_coe)
    exact Measurable.ite hm measurable_const measurable_const
  symm := by
    intro x y
    classical
    have hiff : (∃ i j : Fin n,
        (i : ℝ) / n < (x : ℝ) ∧ (x : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / n ∧
        (j : ℝ) / n < (y : ℝ) ∧ (y : ℝ) ≤ ((j : ℕ) + 1 : ℝ) / n ∧ G.Adj i j) ↔
        (∃ i j : Fin n,
        (i : ℝ) / n < (y : ℝ) ∧ (y : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / n ∧
        (j : ℝ) / n < (x : ℝ) ∧ (x : ℝ) ≤ ((j : ℕ) + 1 : ℝ) / n ∧ G.Adj i j) := by
      constructor <;> rintro ⟨i, j, h1, h2, h3, h4, hadj⟩ <;> exact ⟨j, i, h3, h4, h1, h2, hadj.symm⟩
    simp only [hiff]
  nonneg := by
    classical
    intro p
    split_ifs <;> norm_num
  le_one := by
    classical
    intro p
    split_ifs <;> norm_num

/-- Number of unordered edges in a simple graph on Fin n. -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  letI : DecidablePred (fun e : Fin n × Fin n => e.1 < e.2 ∧ G.Adj e.1 e.2) := Classical.decPred _
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)).card

/-- Erdos-Renyi G(n,p) probability weight of a specific graph G. -/
noncomputable def erWeight {n : ℕ} (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  p ^ (edgeCount G) * (1 - p) ^ (Nat.choose n 2 - edgeCount G)

/-- Erdos-Renyi G(n,p) probability of an event A on simple graphs on Fin n. -/
noncomputable def erProb (n : ℕ) (p : ℝ) (A : Set (SimpleGraph (Fin n))) : ℝ :=
  letI : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  letI : DecidablePred (fun G : SimpleGraph (Fin n) => G ∈ A) := Classical.decPred _
  ∑ G : SimpleGraph (Fin n), if G ∈ A then erWeight p G else 0

/-- Conditional expectation of a bounded continuous function on W~ given G(n,p) in F. -/
noncomputable def condExpect (n : ℕ) (p : ℝ) (F : Set GraphonQuot)
    (g : BoundedContinuousFunction GraphonQuot ℝ) : ℝ :=
  letI : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  letI : DecidablePred (fun G : SimpleGraph (Fin n) => toQuot (graphToGraphon G) ∈ F) := Classical.decPred _
  (∑ G : SimpleGraph (Fin n),
      if toQuot (graphToGraphon G) ∈ F then erWeight p G * g (toQuot (graphToGraphon G)) else 0) /
    erProb n p {G | toQuot (graphToGraphon G) ∈ F}

/-- Minimizers F* of I_p on a subset F of W~. -/
def minimizersQuot (p : ℝ) (F : Set GraphonQuot) : Set GraphonQuot :=
  {w ∈ F | IpQuot p w = sInf (IpQuot p '' F)}

/-- Theorem 3.1 as printed (including finite-n exponential bound for each n >= 1). -/
def claim_2 : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
  ∀ F : Set GraphonQuot, IsClosed F →
    sInf (IpQuot p '' interior F) = sInf (IpQuot p '' F) →
    0 < sInf (IpQuot p '' F) →
    let Fstar := minimizersQuot p F
    Fstar.Nonempty ∧ IsCompact Fstar ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      0 < erProb n p {G | toQuot (graphToGraphon G) ∈ F} →
      erProb n p {G | ε ≤ Metric.infDist (toQuot (graphToGraphon G)) Fstar ∧
          toQuot (graphToGraphon G) ∈ F} /
        erProb n p {G | toQuot (graphToGraphon G) ∈ F} ≤ Real.exp (-C * (n : ℝ) ^ 2)) ∧
    (∀ hStar : GraphonQuot, Fstar = {hStar} →
      ∀ g : BoundedContinuousFunction GraphonQuot ℝ,
        Tendsto (fun n => condExpect n p F g) atTop (nhds (g hStar)))

lemma graphToGraphon_edgeDensity_fin2_top :
    edgeDensity (graphToGraphon (⊤ : SimpleGraph (Fin 2))) = 1 / 2 := by
  let I0 : Set UnitI := {x : UnitI | 0 < (x : ℝ) ∧ (x : ℝ) ≤ (1 / 2 : ℝ)}
  let I1 : Set UnitI := {x : UnitI | (1 / 2 : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ 1}
  have hI0m : MeasurableSet I0 := measurableSet_Ioc.preimage measurable_subtype_coe
  have hI1m : MeasurableSet I1 := measurableSet_Ioc.preimage measurable_subtype_coe
  have hdisj : Disjoint (I0 ×ˢ I1) (I1 ×ˢ I0) := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    linarith [hp1.1.2, hp2.1.1]
  have hfun : (graphToGraphon (⊤ : SimpleGraph (Fin 2))).toFun =
      (I0 ×ˢ I1).indicator (fun _ => (1 : ℝ)) + (I1 ×ˢ I0).indicator (fun _ => (1 : ℝ)) := by
    ext ⟨x, y⟩
    classical
    simp only [graphToGraphon, Pi.add_apply, SimpleGraph.top_adj, Nat.cast_ofNat]
    have hiff : (∃ i j : Fin 2,
        (i : ℝ) / 2 < (x : ℝ) ∧ (x : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / 2 ∧
        (j : ℝ) / 2 < (y : ℝ) ∧ (y : ℝ) ≤ ((j : ℕ) + 1 : ℝ) / 2 ∧ i ≠ j) ↔
        ((x, y) ∈ I0 ×ˢ I1 ∨ (x, y) ∈ I1 ×ˢ I0) := by
      constructor
      · rintro ⟨i, j, hx1, hx2, hy1, hy2, hij⟩
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · left; refine ⟨⟨by norm_num at hx1; exact hx1, by norm_num at hx2; exact hx2⟩,
            ⟨by norm_num at hy1; exact hy1, by norm_num at hy2; exact hy2⟩⟩
        · right; refine ⟨⟨by norm_num at hx1; exact hx1, by norm_num at hx2; exact hx2⟩,
            ⟨by norm_num at hy1; exact hy1, by norm_num at hy2; exact hy2⟩⟩
        · exact absurd rfl hij
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact ⟨0, 1, by simpa [I0] using hx.1, by simpa [I0] using hx.2,
            by simpa [I1] using hy.1, by simpa [I1] using hy.2, by decide⟩
        · exact ⟨1, 0, by simpa [I1] using hx.1, by simpa [I1] using hx.2,
            by simpa [I0] using hy.1, by simpa [I0] using hy.2, by decide⟩
    by_cases h1 : (x, y) ∈ I0 ×ˢ I1
    · have h2 : (x, y) ∉ I1 ×ˢ I0 := Set.disjoint_left.mp hdisj h1
      have hl : ∃ i j : Fin 2, (i : ℝ) / 2 < (x : ℝ) ∧ (x : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / 2 ∧
          (j : ℝ) / 2 < (y : ℝ) ∧ (y : ℝ) ≤ ((j : ℕ) + 1 : ℝ) / 2 ∧ i ≠ j := hiff.mpr (Or.inl h1)
      rw [if_pos hl, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
    · by_cases h2 : (x, y) ∈ I1 ×ˢ I0
      · have hl : ∃ i j : Fin 2, (i : ℝ) / 2 < (x : ℝ) ∧ (x : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / 2 ∧
            (j : ℝ) / 2 < (y : ℝ) ∧ (y : ℝ) ≤ ((j : ℕ) + 1 : ℝ) / 2 ∧ i ≠ j := hiff.mpr (Or.inr h2)
        rw [if_pos hl, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
      · have hl : ¬ ∃ i j : Fin 2, (i : ℝ) / 2 < (x : ℝ) ∧ (x : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / 2 ∧
            (j : ℝ) / 2 < (y : ℝ) ∧ (y : ℝ) ≤ ((j : ℕ) + 1 : ℝ) / 2 ∧ i ≠ j := by
          intro hc; rcases hiff.mp hc with h | h <;> contradiction
        rw [if_neg hl, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
  dsimp [edgeDensity]
  rw [hfun]
  simp only [Pi.add_apply]
  have hi1 : Integrable ((I0 ×ˢ I1).indicator (fun _ => (1 : ℝ))) μ01sq :=
    (integrable_const (1 : ℝ)).indicator (hI0m.prod hI1m)
  have hi2 : Integrable ((I1 ×ˢ I0).indicator (fun _ => (1 : ℝ))) μ01sq :=
    (integrable_const (1 : ℝ)).indicator (hI1m.prod hI0m)
  rw [integral_add hi1 hi2, integral_indicator_const (1 : ℝ) (hI0m.prod hI1m),
      integral_indicator_const (1 : ℝ) (hI1m.prod hI0m)]
  simp only [Measure.real, smul_eq_mul, mul_one, μ01sq, Measure.prod_prod]
  have hm0 : μ01 I0 = ENNReal.ofReal (1 / 2) := by
    have h := μ01_Ioc (a := 0) (b := 1 / 2) le_rfl (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) - 0 = 1 / 2 by norm_num] at h
    exact h
  have hm1 : μ01 I1 = ENNReal.ofReal (1 / 2) := by
    have h := μ01_Ioc (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) le_rfl
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    exact h
  rw [hm0, hm1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

lemma graphToGraphon_edgeDensity_fin2_bot :
    edgeDensity (graphToGraphon (⊥ : SimpleGraph (Fin 2))) = 0 := by
  have hfun : (graphToGraphon (⊥ : SimpleGraph (Fin 2))).toFun = fun _ => 0 := by
    classical
    ext p
    simp [graphToGraphon]
  simp [edgeDensity, hfun]

lemma simpleGraph_fin2_eq_top_or_bot (G : SimpleGraph (Fin 2)) : G = ⊤ ∨ G = ⊥ := by
  by_cases h : G.Adj 0 1
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]
  · right
    have h10 : ¬ G.Adj 1 0 := fun h' => h h'.symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, h10]

theorem refute_claim_2 : ¬ claim_2 := by
  intro hthm
  set p : ℝ := 1 / 4
  have hp0 : 0 < p := by norm_num
  have hp1 : p < 1 := by norm_num
  let F : Set GraphonQuot := {w : GraphonQuot | (2 / 5 : ℝ) ≤ edgeDensityQuot w}
  have hFclosed : IsClosed F := isClosed_le continuous_const continuous_edgeDensityQuot
  set u0 : ℝ := 2 / 5
  have hu00 : 0 < u0 := by norm_num
  have hu01 : u0 < 1 := by norm_num
  set slope : ℝ := (1 / 2 : ℝ) * Real.log (u0 * (1 - p) / (p * (1 - u0)))
  have hslope_pos : 0 < slope := by
    apply mul_pos (by norm_num)
    apply Real.log_pos
    rw [one_lt_div (by norm_num : (0 : ℝ) < p * (1 - u0))]
    norm_num [p, u0]
  have hlb : ∀ w : GraphonQuot, ipScalar p u0 + slope * (edgeDensityQuot w - u0) ≤ IpQuot p w := by
    intro w
    dsimp [IpQuot, IpGraphon, edgeDensityQuot, edgeDensity]
    have hpw : ∀ z, ipScalar p u0 + slope * (w.out.toFun z - u0) ≤ ipScalar p (w.out.toFun z) :=
      fun z => ipScalar_tangent_le hp0 hp1 hu00 hu01 (w.out.nonneg z) (w.out.le_one z)
    have hsub_int : Integrable (fun z => w.out.toFun z - u0) μ01sq :=
      w.out.integrable.sub (integrable_const u0)
    have hint1 : Integrable (fun z => ipScalar p u0 + slope * (w.out.toFun z - u0)) μ01sq :=
      (integrable_const (ipScalar p u0)).add (hsub_int.const_mul slope)
    have hint := integral_mono hint1 (IpGraphon_integrable hp0 hp1 w.out) hpw
    have hcalc : ∫ z, (ipScalar p u0 + slope * (w.out.toFun z - u0)) ∂μ01sq =
        ipScalar p u0 + slope * ((∫ z, w.out.toFun z ∂μ01sq) - u0) := by
      rw [integral_add (integrable_const (ipScalar p u0)) (hsub_int.const_mul slope),
          integral_const, integral_const_mul, integral_sub w.out.integrable (integrable_const u0),
          integral_const]
      simp [Measure.real]
    rwa [hcalc] at hint
  have hinfF : sInf (IpQuot p '' F) = ipScalar p u0 := by
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0, ?_⟩
        rintro _ ⟨w, _, rfl⟩
        exact IpGraphon_nonneg hp0 hp1 w.out
      · refine ⟨toQuot (constGraphon u0 hu00.le hu01.le), ?_, ?_⟩
        · simp [F, edgeDensityQuot_mk, edgeDensity_const, u0]
        · rw [IpQuot_mk hp0 hp1, IpGraphon_const]
    · apply le_csInf
      · exact ⟨_, ⟨toQuot (constGraphon u0 hu00.le hu01.le),
          by simp [F, edgeDensityQuot_mk, edgeDensity_const, u0], rfl⟩⟩
      · rintro _ ⟨w, hw, rfl⟩
        have h1 := hlb w
        have h2 : 0 ≤ slope * (edgeDensityQuot w - u0) :=
          mul_nonneg hslope_pos.le (sub_nonneg.mpr hw)
        linarith
  have hinfIntF : sInf (IpQuot p '' interior F) = ipScalar p u0 := by
    have hneInt : (IpQuot p '' interior F).Nonempty := by
      have hopen : IsOpen {w : GraphonQuot | u0 < edgeDensityQuot w} :=
        isOpen_lt continuous_const continuous_edgeDensityQuot
      have hsub : {w : GraphonQuot | u0 < edgeDensityQuot w} ⊆ interior F :=
        interior_maximal (fun w hw => show (2 / 5 : ℝ) ≤ edgeDensityQuot w from le_of_lt hw) hopen
      refine ⟨_, toQuot (constGraphon (1 / 2) (by norm_num) (by norm_num)), hsub ?_, rfl⟩
      simp only [Set.mem_setOf_eq, edgeDensityQuot_mk, edgeDensity_const, u0]
      norm_num
    apply le_antisymm
    · by_contra hgt
      push_neg at hgt
      have hcont : ContinuousWithinAt (ipScalar p) (Set.Icc 0 1) u0 :=
        (continuousOn_ipScalar hp0 hp1) u0 ⟨hu00.le, hu01.le⟩
      have hnhds : Set.Iio (sInf (IpQuot p '' interior F)) ∈ nhds (ipScalar p u0) :=
        Iio_mem_nhds hgt
      have hev := (Metric.continuousWithinAt_iff.mp hcont)
        (sInf (IpQuot p '' interior F) - ipScalar p u0) (sub_pos.mpr hgt)
      rcases hev with ⟨δ, hδ, hδstep⟩
      set r := min (u0 + δ / 2) (1 / 2)
      have hr_gt : u0 < r := lt_min (by linarith) (by norm_num [u0])
      have hr0 : 0 ≤ r := hu00.le.trans hr_gt.le
      have hr1 : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
      have hdist : dist r u0 < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)]
        calc r - u0 ≤ (u0 + δ / 2) - u0 := sub_le_sub_right (min_le_left _ _) u0
          _ = δ / 2 := by ring
          _ < δ := half_lt_self hδ
      have hval_lt : ipScalar p r < sInf (IpQuot p '' interior F) := by
        have := hδstep ⟨hr0, hr1⟩ hdist
        rw [Real.dist_eq] at this
        linarith [(abs_lt.mp this).2]
      have hopen : IsOpen {w : GraphonQuot | u0 < edgeDensityQuot w} :=
        isOpen_lt continuous_const continuous_edgeDensityQuot
      have hsub : {w : GraphonQuot | u0 < edgeDensityQuot w} ⊆ interior F :=
        interior_maximal (fun w hw => show (2 / 5 : ℝ) ≤ edgeDensityQuot w from le_of_lt hw) hopen
      have hmem : ipScalar p r ∈ IpQuot p '' interior F := by
        refine ⟨toQuot (constGraphon r hr0 hr1), hsub ?_, ?_⟩
        · simpa [edgeDensityQuot_mk, edgeDensity_const] using hr_gt
        · rw [IpQuot_mk hp0 hp1, IpGraphon_const]
      have hle := csInf_le (⟨0, by rintro _ ⟨w, _, rfl⟩; exact IpGraphon_nonneg hp0 hp1 w.out⟩) hmem
      linarith
    · rw [← hinfF]
      exact csInf_le_csInf (⟨0, by rintro _ ⟨w, _, rfl⟩; exact IpGraphon_nonneg hp0 hp1 w.out⟩)
        hneInt (Set.image_mono interior_subset)
  have hposF : 0 < sInf (IpQuot p '' F) := by
    rw [hinfF]
    have hsq := ipScalar_ge_sq hp0 hp1 hu00.le hu01.le
    have : (0 : ℝ) < (u0 - p) ^ 2 := by norm_num [u0, p]
    linarith
  have hres := hthm p hp0 hp1 F hFclosed (by rw [hinfIntF, hinfF]) hposF
  rcases hres with ⟨hFstar_ne, _, hbound, _⟩
  rcases hbound (1 / 10) (by norm_num) with ⟨C, hCpos, hC⟩
  have hFstar_ed : ∀ w ∈ minimizersQuot p F, edgeDensityQuot w = u0 := by
    intro w ⟨hwF, hwmin⟩
    rw [hinfF] at hwmin
    have h1 := hlb w
    rw [hwmin] at h1
    have hle : edgeDensityQuot w ≤ u0 := by nlinarith
    exact le_antisymm hle hwF
  have htop_in : toQuot (graphToGraphon (⊤ : SimpleGraph (Fin 2))) ∈ F := by
    simp [F, edgeDensityQuot_mk, graphToGraphon_edgeDensity_fin2_top]
    norm_num
  have hbot_notin : toQuot (graphToGraphon (⊥ : SimpleGraph (Fin 2))) ∉ F := by
    simp [F, edgeDensityQuot_mk, graphToGraphon_edgeDensity_fin2_bot]
  have htop_dist : (1 / 10 : ℝ) ≤
      Metric.infDist (toQuot (graphToGraphon (⊤ : SimpleGraph (Fin 2)))) (minimizersQuot p F) := by
    rw [Metric.le_infDist hFstar_ne]
    intro w hw
    have hed := hFstar_ed w hw
    have hd := abs_edgeDensityQuot_sub_le_dist (toQuot (graphToGraphon (⊤ : SimpleGraph (Fin 2)))) w
    rw [edgeDensityQuot_mk, graphToGraphon_edgeDensity_fin2_top, hed] at hd
    have : |(1 / 2 : ℝ) - u0| = 1 / 10 := by norm_num [u0]
    linarith
  have hevent_eq : {G : SimpleGraph (Fin 2) | toQuot (graphToGraphon G) ∈ F} = {⊤} := by
    ext G
    rcases simpleGraph_fin2_eq_top_or_bot G with rfl | rfl
    · simp [htop_in]
    · simp [hbot_notin]
  have hnum_eq : {G : SimpleGraph (Fin 2) | (1 / 10 : ℝ) ≤
      Metric.infDist (toQuot (graphToGraphon G)) (minimizersQuot p F) ∧
      toQuot (graphToGraphon G) ∈ F} = {⊤} := by
    ext G
    rcases simpleGraph_fin2_eq_top_or_bot G with rfl | rfl
    · constructor
      · intro _; exact Set.mem_singleton _
      · intro _; exact ⟨htop_dist, htop_in⟩
    · simp [hbot_notin]
  have hprob_pos : 0 < erProb 2 p {G | toQuot (graphToGraphon G) ∈ F} := by
    rw [hevent_eq]
    unfold erProb
    rw [Finset.sum_eq_single (⊤ : SimpleGraph (Fin 2))]
    · simp only [Set.mem_singleton_iff, ↓reduceIte]
      dsimp [erWeight]
      positivity [sub_pos.mpr hp1]
    · intro G _ hG
      simp [hG]
    · intro hnot; simp at hnot
  have hinst := hC 2 (by norm_num) hprob_pos
  simp only [Nat.cast_ofNat] at hinst
  have htop_pos : 0 < erProb 2 p {⊤} := by rwa [← hevent_eq]
  rw [hnum_eq, hevent_eq, div_self htop_pos.ne'] at hinst
  have hexp_lt : Real.exp (-C * (2 : ℝ) ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  linarith

/-- Triangle density T(f) = (1/6) int_{[0,1]^3} f(x,y) f(y,z) f(z,x) dx dy dz. -/
noncomputable def triangleDensity (f : Graphon) : ℝ :=
  (1 / 6 : ℝ) * ∫ q, f.toFun (q.1, q.2.1) * f.toFun (q.2.1, q.2.2) * f.toFun (q.2.2, q.1) ∂μ01cube

noncomputable def triangleDensityQuot (w : GraphonQuot) : ℝ :=
  triangleDensity w.out

lemma meas_p12 : Measurable (fun q : UnitI × UnitI × UnitI => (q.1, q.2.1)) :=
  Measurable.prodMk measurable_fst (measurable_fst.comp measurable_snd)

lemma meas_p23 : Measurable (fun q : UnitI × UnitI × UnitI => (q.2.1, q.2.2)) :=
  Measurable.prodMk (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

lemma meas_p31 : Measurable (fun q : UnitI × UnitI × UnitI => (q.2.2, q.1)) :=
  Measurable.prodMk (measurable_snd.comp measurable_snd) measurable_fst

def cycCube : (UnitI × UnitI × UnitI) ≃ᵐ (UnitI × UnitI × UnitI) where
  toFun := fun q => (q.2.2, (q.1, q.2.1))
  invFun := fun q => (q.2.1, (q.2.2, q.1))
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl
  measurable_toFun := Measurable.prodMk (measurable_snd.comp measurable_snd) meas_p12
  measurable_invFun := Measurable.prodMk (measurable_fst.comp measurable_snd) meas_p31

lemma cycCube_apply (q : UnitI × UnitI × UnitI) : cycCube q = (q.2.2, (q.1, q.2.1)) := rfl

lemma cycCube_symm_apply (q : UnitI × UnitI × UnitI) : cycCube.symm q = (q.2.1, (q.2.2, q.1)) := rfl

lemma cycCube_mp : MeasurePreserving cycCube μ01cube μ01cube := by
  refine ⟨cycCube.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply cycCube.measurable hs]
  have h1 : μ01cube (cycCube ⁻¹' s) =
      ∫⁻ q, (cycCube ⁻¹' s).indicator (1 : UnitI × UnitI × UnitI → ENNReal) q ∂μ01cube :=
    (lintegral_indicator_one (cycCube.measurable hs)).symm
  have h2 : μ01cube s = ∫⁻ q, s.indicator (1 : UnitI × UnitI × UnitI → ENNReal) q ∂μ01cube :=
    (lintegral_indicator_one hs).symm
  rw [h1, h2]
  dsimp [μ01cube]
  have hmi1 : Measurable (fun q : UnitI × (UnitI × UnitI) =>
      (cycCube ⁻¹' s).indicator (1 : UnitI × UnitI × UnitI → ENNReal) q) :=
    measurable_const.indicator (cycCube.measurable hs)
  have hmi2 : Measurable (fun q : UnitI × (UnitI × UnitI) =>
      s.indicator (1 : UnitI × UnitI × UnitI → ENNReal) q) :=
    measurable_const.indicator hs
  rw [lintegral_prod _ hmi1.aemeasurable, lintegral_prod _ hmi2.aemeasurable]
  have hinner1 : ∀ x : UnitI,
      ∫⁻ yz : UnitI × UnitI, (cycCube ⁻¹' s).indicator (1 : UnitI × UnitI × UnitI → ENNReal) (x, yz) ∂(μ01.prod μ01) =
      ∫⁻ y : UnitI, ∫⁻ z : UnitI, s.indicator (1 : UnitI × UnitI × UnitI → ENNReal) (z, x, y) ∂μ01 ∂μ01 := by
    intro x
    have hm : Measurable (fun yz : UnitI × UnitI =>
        (cycCube ⁻¹' s).indicator (1 : UnitI × UnitI × UnitI → ENNReal) (x, yz)) :=
      hmi1.comp (Measurable.prodMk measurable_const measurable_id)
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun y => lintegral_congr fun z => ?_
    by_cases h : (z, x, y) ∈ s <;> simp [cycCube, h]
  have hinner2 : ∀ z : UnitI,
      ∫⁻ xy : UnitI × UnitI, s.indicator (1 : UnitI × UnitI × UnitI → ENNReal) (z, xy) ∂(μ01.prod μ01) =
      ∫⁻ x : UnitI, ∫⁻ y : UnitI, s.indicator (1 : UnitI × UnitI × UnitI → ENNReal) (z, x, y) ∂μ01 ∂μ01 := by
    intro z
    have hm : Measurable (fun xy : UnitI × UnitI =>
        s.indicator (1 : UnitI × UnitI × UnitI → ENNReal) (z, xy)) :=
      hmi2.comp (Measurable.prodMk measurable_const measurable_id)
    exact lintegral_prod _ hm.aemeasurable
  simp_rw [hinner1, hinner2]
  have hswap1 : ∀ x : UnitI,
      ∫⁻ y : UnitI, ∫⁻ z : UnitI, s.indicator (1 : UnitI × UnitI × UnitI → ENNReal) (z, x, y) ∂μ01 ∂μ01 =
      ∫⁻ z : UnitI, ∫⁻ y : UnitI, s.indicator (1 : UnitI × UnitI × UnitI → ENNReal) (z, x, y) ∂μ01 ∂μ01 := by
    intro x
    have hm : Measurable (fun yz : UnitI × UnitI =>
        s.indicator (1 : UnitI × UnitI × UnitI → ENNReal) (yz.2, x, yz.1)) :=
      hmi2.comp (Measurable.prodMk measurable_snd (Measurable.prodMk measurable_const measurable_fst))
    exact lintegral_lintegral_swap hm.aemeasurable
  simp_rw [hswap1]
  have hm_outer : Measurable (fun xz : UnitI × UnitI =>
      ∫⁻ y : UnitI, s.indicator (1 : UnitI × UnitI × UnitI → ENNReal) (xz.2, xz.1, y) ∂μ01) := by
    have hm3 : Measurable (fun p : (UnitI × UnitI) × UnitI =>
        s.indicator (1 : UnitI × UnitI × UnitI → ENNReal) (p.1.2, p.1.1, p.2)) :=
      hmi2.comp (Measurable.prodMk (measurable_snd.comp measurable_fst)
        (Measurable.prodMk (measurable_fst.comp measurable_fst) measurable_snd))
    exact hm3.lintegral_prod_right'
  exact lintegral_lintegral_swap hm_outer.aemeasurable

lemma cycCube_symm_mp : MeasurePreserving cycCube.symm μ01cube μ01cube := by
  have heq : (cycCube.symm : UnitI × UnitI × UnitI → UnitI × UnitI × UnitI) = cycCube ∘ cycCube := by
    ext ⟨x, y, z⟩ <;> rfl
  rw [heq]
  exact cycCube_mp.comp cycCube_mp

lemma triangleDensity_integrable (f : Graphon) :
    Integrable (fun q : UnitI × UnitI × UnitI =>
      f.toFun (q.1, q.2.1) * f.toFun (q.2.1, q.2.2) * f.toFun (q.2.2, q.1)) μ01cube := by
  have hm1 : Measurable (fun q : UnitI × UnitI × UnitI => f.toFun (q.1, q.2.1)) := f.measurable.comp meas_p12
  have hm2 : Measurable (fun q : UnitI × UnitI × UnitI => f.toFun (q.2.1, q.2.2)) := f.measurable.comp meas_p23
  have hm3 : Measurable (fun q : UnitI × UnitI × UnitI => f.toFun (q.2.2, q.1)) := f.measurable.comp meas_p31
  refine Integrable.of_bound ((hm1.mul hm2).mul hm3).aestronglyMeasurable 1 (Eventually.of_forall ?_)
  intro q
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (f.nonneg _) (f.nonneg _)) (f.nonneg _))]
  have h1 := f.le_one (q.1, q.2.1)
  have h2 := f.le_one (q.2.1, q.2.2)
  have h3 := f.le_one (q.2.2, q.1)
  have h10 := f.nonneg (q.1, q.2.1)
  have h20 := f.nonneg (q.2.1, q.2.2)
  have h30 := f.nonneg (q.2.2, q.1)
  nlinarith [mul_nonneg h10 h20]

lemma triangleDensity_nonneg (f : Graphon) : 0 ≤ triangleDensity f := by
  dsimp [triangleDensity]
  apply mul_nonneg (by norm_num)
  exact integral_nonneg (fun q => mul_nonneg (mul_nonneg (f.nonneg _) (f.nonneg _)) (f.nonneg _))

lemma triangleDensity_le (f : Graphon) : triangleDensity f ≤ 1 / 6 := by
  dsimp [triangleDensity]
  have hle : ∫ q, f.toFun (q.1, q.2.1) * f.toFun (q.2.1, q.2.2) * f.toFun (q.2.2, q.1) ∂μ01cube ≤
      ∫ _q, (1 : ℝ) ∂μ01cube := by
    refine integral_mono (triangleDensity_integrable f) (integrable_const 1) (fun q => ?_)
    have h1 := f.le_one (q.1, q.2.1)
    have h2 := f.le_one (q.2.1, q.2.2)
    have h3 := f.le_one (q.2.2, q.1)
    have h10 := f.nonneg (q.1, q.2.1)
    have h20 := f.nonneg (q.2.1, q.2.2)
    have h30 := f.nonneg (q.2.2, q.1)
    nlinarith [mul_nonneg h10 h20]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] at hle
  linarith

lemma triangleDensity_const (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    triangleDensity (constGraphon c hc0 hc1) = c ^ 3 / 6 := by
  simp [triangleDensity, constGraphon, Measure.real]
  ring

lemma triangleDensity_pullback (f : Graphon) (σ : MPBij) :
    triangleDensity (f.pullback σ) = triangleDensity f := by
  dsimp [triangleDensity, Graphon.pullback]
  congr 1
  let e : (UnitI × UnitI × UnitI) ≃ᵐ (UnitI × UnitI × UnitI) :=
    σ.equiv.prodCongr (σ.equiv.prodCongr σ.equiv)
  have hmp : MeasurePreserving e μ01cube μ01cube := σ.mp.prod (σ.mp.prod σ.mp)
  exact hmp.integral_comp e.measurableEmbedding
    (fun q : UnitI × UnitI × UnitI => f.toFun (q.1, q.2.1) * f.toFun (q.2.1, q.2.2) * f.toFun (q.2.2, q.1))

lemma weighted_cut_bound (f g : Graphon) {u v : UnitI → ℝ}
    (hu_m : Measurable u) (hv_m : Measurable v)
    (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1)
    (hv0 : ∀ y, 0 ≤ v y) (hv1 : ∀ y, v y ≤ 1) :
    |∫ p, (f.toFun p - g.toFun p) * u p.1 * v p.2 ∂μ01sq| ≤ cutDist f g := by
  have hlayer : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      a = ∫ s : UnitI, (if (s : ℝ) ≤ a then (1 : ℝ) else 0) ∂μ01 := by
    intro a ha0 ha1
    have hset : {s : UnitI | (s : ℝ) ≤ a} = Subtype.val ⁻¹' Set.Iic a := rfl
    have hm : MeasurableSet {s : UnitI | (s : ℝ) ≤ a} := measurableSet_Iic.preimage measurable_subtype_coe
    have hind : (fun s : UnitI => if (s : ℝ) ≤ a then (1 : ℝ) else 0) =
        {s : UnitI | (s : ℝ) ≤ a}.indicator (fun _ => (1 : ℝ)) := by
      ext s; by_cases h : (s : ℝ) ≤ a <;> simp [h]
    rw [hind, integral_indicator_const (1 : ℝ) hm, Measure.real, smul_eq_mul, mul_one, μ01_le_real ha0 ha1]
  have hrew : ∀ p : UnitI × UnitI,
      (f.toFun p - g.toFun p) * u p.1 * v p.2 =
      ∫ q : UnitI × UnitI,
        (if (q.1 : ℝ) ≤ u p.1 ∧ (q.2 : ℝ) ≤ v p.2 then f.toFun p - g.toFun p else 0) ∂μ01sq := by
    intro p
    have hu_eq := hlayer (u p.1) (hu0 p.1) (hu1 p.1)
    have hv_eq := hlayer (v p.2) (hv0 p.2) (hv1 p.2)
    have hprod : (∫ s : UnitI, (if (s : ℝ) ≤ u p.1 then (1 : ℝ) else 0) ∂μ01) *
        (∫ t : UnitI, (if (t : ℝ) ≤ v p.2 then (1 : ℝ) else 0) ∂μ01) =
        ∫ q : UnitI × UnitI, (if (q.1 : ℝ) ≤ u p.1 then (1 : ℝ) else 0) *
          (if (q.2 : ℝ) ≤ v p.2 then (1 : ℝ) else 0) ∂μ01sq :=
      (integral_prod_mul _ _).symm
    calc (f.toFun p - g.toFun p) * u p.1 * v p.2
        = (f.toFun p - g.toFun p) *
            ((∫ s : UnitI, (if (s : ℝ) ≤ u p.1 then (1 : ℝ) else 0) ∂μ01) *
             (∫ t : UnitI, (if (t : ℝ) ≤ v p.2 then (1 : ℝ) else 0) ∂μ01)) := by
            rw [← hu_eq, ← hv_eq, mul_assoc]
      _ = (f.toFun p - g.toFun p) *
            ∫ q : UnitI × UnitI, (if (q.1 : ℝ) ≤ u p.1 then (1 : ℝ) else 0) *
              (if (q.2 : ℝ) ≤ v p.2 then (1 : ℝ) else 0) ∂μ01sq := by rw [hprod]
      _ = ∫ q : UnitI × UnitI, (f.toFun p - g.toFun p) *
            ((if (q.1 : ℝ) ≤ u p.1 then (1 : ℝ) else 0) *
             (if (q.2 : ℝ) ≤ v p.2 then (1 : ℝ) else 0)) ∂μ01sq := (integral_const_mul _ _).symm
      _ = ∫ q : UnitI × UnitI,
            (if (q.1 : ℝ) ≤ u p.1 ∧ (q.2 : ℝ) ≤ v p.2 then f.toFun p - g.toFun p else 0) ∂μ01sq := by
            refine integral_congr_ae (Eventually.of_forall fun q => ?_)
            by_cases h1 : (q.1 : ℝ) ≤ u p.1 <;> by_cases h2 : (q.2 : ℝ) ≤ v p.2 <;> simp [h1, h2]
  simp_rw [hrew]
  let F : (UnitI × UnitI) × (UnitI × UnitI) → ℝ := fun pq =>
    if (pq.2.1 : ℝ) ≤ u pq.1.1 ∧ (pq.2.2 : ℝ) ≤ v pq.1.2 then f.toFun pq.1 - g.toFun pq.1 else 0
  have hFm : Measurable F := by
    have h1 : MeasurableSet {pq : (UnitI × UnitI) × (UnitI × UnitI) | (pq.2.1 : ℝ) ≤ u pq.1.1} :=
      measurableSet_le (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
        (hu_m.comp (measurable_fst.comp measurable_fst))
    have h2 : MeasurableSet {pq : (UnitI × UnitI) × (UnitI × UnitI) | (pq.2.2 : ℝ) ≤ v pq.1.2} :=
      measurableSet_le (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))
        (hv_m.comp (measurable_snd.comp measurable_fst))
    exact Measurable.ite (h1.inter h2) ((f.measurable.sub g.measurable).comp measurable_fst) measurable_const
  have hFint : Integrable F (μ01sq.prod μ01sq) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable 1 (Eventually.of_forall fun pq => ?_)
    change ‖if (pq.2.1 : ℝ) ≤ u pq.1.1 ∧ (pq.2.2 : ℝ) ≤ v pq.1.2 then f.toFun pq.1 - g.toFun pq.1 else 0‖ ≤ 1
    by_cases h : (pq.2.1 : ℝ) ≤ u pq.1.1 ∧ (pq.2.2 : ℝ) ≤ v pq.1.2
    · simp only [h.1, h.2, and_self, ↓reduceIte, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [f.nonneg pq.1, f.le_one pq.1, g.nonneg pq.1, g.le_one pq.1]
    · simp only [h, ↓reduceIte, norm_zero, zero_le_one]
  change |∫ p : UnitI × UnitI, (∫ q : UnitI × UnitI, F (p, q) ∂μ01sq) ∂μ01sq| ≤ cutDist f g
  rw [integral_integral_swap hFint]
  calc |∫ q : UnitI × UnitI, (∫ p : UnitI × UnitI, F (p, q) ∂μ01sq) ∂μ01sq|
      ≤ ∫ q : UnitI × UnitI, |∫ p : UnitI × UnitI, F (p, q) ∂μ01sq| ∂μ01sq := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := μ01sq) (fun q : UnitI × UnitI => ∫ p : UnitI × UnitI, F (p, q) ∂μ01sq)
    _ ≤ ∫ _q : UnitI × UnitI, cutDist f g ∂μ01sq := by
        refine integral_mono hFint.integral_prod_right.abs (integrable_const _) (fun q => ?_)
        set S : Set UnitI := {x : UnitI | (q.1 : ℝ) ≤ u x}
        set T : Set UnitI := {y : UnitI | (q.2 : ℝ) ≤ v y}
        have hSm : MeasurableSet S := measurableSet_le measurable_const hu_m
        have hTm : MeasurableSet T := measurableSet_le measurable_const hv_m
        have heq : (fun p : UnitI × UnitI => F (p, q)) =
            (S ×ˢ T).indicator (fun p => f.toFun p - g.toFun p) := by
          ext p
          by_cases h : (q.1 : ℝ) ≤ u p.1 ∧ (q.2 : ℝ) ≤ v p.2
          · simp only [F, S, T, Set.indicator_apply, Set.mem_prod, Set.mem_setOf_eq, h.1, h.2, and_self, ↓reduceIte]
          · simp only [F, S, T, Set.indicator_apply, Set.mem_prod, Set.mem_setOf_eq, h, ↓reduceIte]
        rw [heq, integral_indicator (hSm.prod hTm)]
        exact abs_setIntegral_sub_le_cutDist f g hSm hTm
    _ = cutDist f g := by simp [Measure.real]

set_option maxHeartbeats 400000 in
lemma abs_triangleDensity_sub_le_cutDist (f g : Graphon) :
    |triangleDensity f - triangleDensity g| ≤ (1 / 2 : ℝ) * cutDist f g := by
  dsimp [triangleDensity]
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
      ← integral_sub (triangleDensity_integrable f) (triangleDensity_integrable g)]
  let t1 : UnitI × UnitI × UnitI → ℝ := fun q =>
    (f.toFun (q.1, q.2.1) - g.toFun (q.1, q.2.1)) * f.toFun (q.2.1, q.2.2) * f.toFun (q.2.2, q.1)
  let t2 : UnitI × UnitI × UnitI → ℝ := fun q =>
    g.toFun (q.1, q.2.1) * (f.toFun (q.2.1, q.2.2) - g.toFun (q.2.1, q.2.2)) * f.toFun (q.2.2, q.1)
  let t3 : UnitI × UnitI × UnitI → ℝ := fun q =>
    g.toFun (q.1, q.2.1) * g.toFun (q.2.1, q.2.2) * (f.toFun (q.2.2, q.1) - g.toFun (q.2.2, q.1))
  have hsplit : (fun q : UnitI × UnitI × UnitI =>
      f.toFun (q.1, q.2.1) * f.toFun (q.2.1, q.2.2) * f.toFun (q.2.2, q.1) -
      g.toFun (q.1, q.2.1) * g.toFun (q.2.1, q.2.2) * g.toFun (q.2.2, q.1)) =
      fun q => t1 q + t2 q + t3 q := by
    ext q; dsimp [t1, t2, t3]; ring
  have hint_t : ∀ (a b c d : Graphon),
      Integrable (fun q : UnitI × UnitI × UnitI =>
        (a.toFun (q.1, q.2.1) - b.toFun (q.1, q.2.1)) * c.toFun (q.2.1, q.2.2) * d.toFun (q.2.2, q.1))
        μ01cube := by
    intro a b c d
    have hm1 := (a.measurable.sub b.measurable).comp meas_p12
    have hm2 := c.measurable.comp meas_p23
    have hm3 := d.measurable.comp meas_p31
    refine Integrable.of_bound ((hm1.mul hm2).mul hm3).aestronglyMeasurable 1 (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |a.toFun (q.1, q.2.1) - b.toFun (q.1, q.2.1)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [a.nonneg (q.1, q.2.1), a.le_one (q.1, q.2.1),
        b.nonneg (q.1, q.2.1), b.le_one (q.1, q.2.1)]
    have h2 : |c.toFun (q.2.1, q.2.2)| ≤ 1 := by
      rw [abs_of_nonneg (c.nonneg (q.2.1, q.2.2))]; exact c.le_one (q.2.1, q.2.2)
    have h3 : |d.toFun (q.2.2, q.1)| ≤ 1 := by
      rw [abs_of_nonneg (d.nonneg (q.2.2, q.1))]; exact d.le_one (q.2.2, q.1)
    calc |a.toFun (q.1, q.2.1) - b.toFun (q.1, q.2.1)| * |c.toFun (q.2.1, q.2.2)| * |d.toFun (q.2.2, q.1)|
        ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hcycb : ∀ (c d : Graphon),
      |∫ q : UnitI × UnitI × UnitI,
        (f.toFun (q.1, q.2.1) - g.toFun (q.1, q.2.1)) * c.toFun (q.2.1, q.2.2) * d.toFun (q.2.2, q.1)
        ∂μ01cube| ≤ cutDist f g := by
    intro c d
    have hrew := (cycCube_mp.integral_comp cycCube.measurableEmbedding (fun r : UnitI × (UnitI × UnitI) =>
      (f.toFun r.2 - g.toFun r.2) * d.toFun (r.1, r.2.1) * c.toFun (r.2.2, r.1))).symm
    have heq_f : (fun q : UnitI × UnitI × UnitI =>
        (f.toFun (q.1, q.2.1) - g.toFun (q.1, q.2.1)) * c.toFun (q.2.1, q.2.2) * d.toFun (q.2.2, q.1)) =
        fun q => (f.toFun (cycCube q).2 - g.toFun (cycCube q).2) * d.toFun ((cycCube q).1, (cycCube q).2.1) *
          c.toFun ((cycCube q).2.2, (cycCube q).1) := by
      ext ⟨x, y, z⟩; simp only [cycCube_apply]; ring
    rw [heq_f, ← hrew]
    have hint_r : Integrable (fun r : UnitI × (UnitI × UnitI) =>
        (f.toFun r.2 - g.toFun r.2) * d.toFun (r.1, r.2.1) * c.toFun (r.2.2, r.1)) (μ01.prod μ01sq) := by
      have hm1 : Measurable (fun r : UnitI × (UnitI × UnitI) => f.toFun r.2 - g.toFun r.2) :=
        (f.measurable.sub g.measurable).comp measurable_snd
      have hm2 : Measurable (fun r : UnitI × (UnitI × UnitI) => d.toFun (r.1, r.2.1)) :=
        d.measurable.comp (Measurable.prodMk measurable_fst (measurable_fst.comp measurable_snd))
      have hm3 : Measurable (fun r : UnitI × (UnitI × UnitI) => c.toFun (r.2.2, r.1)) :=
        c.measurable.comp (Measurable.prodMk (measurable_snd.comp measurable_snd) measurable_fst)
      refine Integrable.of_bound ((hm1.mul hm2).mul hm3).aestronglyMeasurable 1 (Eventually.of_forall fun r => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |f.toFun r.2 - g.toFun r.2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [f.nonneg r.2, f.le_one r.2, g.nonneg r.2, g.le_one r.2]
      have h2 : |d.toFun (r.1, r.2.1)| ≤ 1 := by
        rw [abs_of_nonneg (d.nonneg (r.1, r.2.1))]; exact d.le_one (r.1, r.2.1)
      have h3 : |c.toFun (r.2.2, r.1)| ≤ 1 := by
        rw [abs_of_nonneg (c.nonneg (r.2.2, r.1))]; exact c.le_one (r.2.2, r.1)
      calc |f.toFun r.2 - g.toFun r.2| * |d.toFun (r.1, r.2.1)| * |c.toFun (r.2.2, r.1)|
          ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    change |∫ r : UnitI × (UnitI × UnitI),
        (f.toFun r.2 - g.toFun r.2) * d.toFun (r.1, r.2.1) * c.toFun (r.2.2, r.1) ∂(μ01.prod μ01sq)| ≤ cutDist f g
    rw [integral_prod _ hint_r]
    calc |∫ z : UnitI, (∫ p : UnitI × UnitI,
            (f.toFun p - g.toFun p) * d.toFun (z, p.1) * c.toFun (p.2, z) ∂μ01sq) ∂μ01|
        ≤ ∫ z : UnitI, |∫ p : UnitI × UnitI,
            (f.toFun p - g.toFun p) * d.toFun (z, p.1) * c.toFun (p.2, z) ∂μ01sq| ∂μ01 := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := μ01)
              (fun z : UnitI => ∫ p : UnitI × UnitI, (f.toFun p - g.toFun p) * d.toFun (z, p.1) * c.toFun (p.2, z) ∂μ01sq)
      _ ≤ ∫ _z : UnitI, cutDist f g ∂μ01 := by
          refine integral_mono hint_r.integral_prod_left.abs (integrable_const _) (fun z => ?_)
          have hu_m : Measurable (fun x : UnitI => d.toFun (z, x)) :=
            d.measurable.comp (measurable_const.prodMk measurable_id)
          have hv_m : Measurable (fun y : UnitI => c.toFun (y, z)) :=
            c.measurable.comp (measurable_id.prodMk measurable_const)
          exact weighted_cut_bound f g (u := fun x => d.toFun (z, x)) (v := fun y => c.toFun (y, z))
            hu_m hv_m (fun x => d.nonneg (z, x)) (fun x => d.le_one (z, x))
            (fun y => c.nonneg (y, z)) (fun y => c.le_one (y, z))
      _ = cutDist f g := by simp [Measure.real]
  have ht2_eq : ∫ q, t2 q ∂μ01cube =
      ∫ q, (f.toFun (q.1, q.2.1) - g.toFun (q.1, q.2.1)) * f.toFun (q.2.1, q.2.2) * g.toFun (q.2.2, q.1) ∂μ01cube := by
    have h := cycCube_symm_mp.integral_comp cycCube.symm.measurableEmbedding
      (fun q : UnitI × UnitI × UnitI =>
        (f.toFun (q.1, q.2.1) - g.toFun (q.1, q.2.1)) * f.toFun (q.2.1, q.2.2) * g.toFun (q.2.2, q.1))
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun ⟨x, y, z⟩ => ?_)
    simp only [t2, cycCube_symm_apply]; ring
  have ht3_eq : ∫ q, t3 q ∂μ01cube =
      ∫ q, (f.toFun (q.1, q.2.1) - g.toFun (q.1, q.2.1)) * g.toFun (q.2.1, q.2.2) * g.toFun (q.2.2, q.1) ∂μ01cube := by
    have h := cycCube_mp.integral_comp cycCube.measurableEmbedding
      (fun q : UnitI × UnitI × UnitI =>
        (f.toFun (q.1, q.2.1) - g.toFun (q.1, q.2.1)) * g.toFun (q.2.1, q.2.2) * g.toFun (q.2.2, q.1))
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun ⟨x, y, z⟩ => ?_)
    simp only [t3, cycCube_apply]; ring
  have hint1 : Integrable t1 μ01cube := hint_t f g f f
  have hint2 : Integrable t2 μ01cube := by
    have hm1 := g.measurable.comp meas_p12
    have hm2 := (f.measurable.sub g.measurable).comp meas_p23
    have hm3 := f.measurable.comp meas_p31
    refine Integrable.of_bound ((hm1.mul hm2).mul hm3).aestronglyMeasurable 1 (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |g.toFun (q.1, q.2.1)| ≤ 1 := by
      rw [abs_of_nonneg (g.nonneg (q.1, q.2.1))]; exact g.le_one (q.1, q.2.1)
    have h2 : |f.toFun (q.2.1, q.2.2) - g.toFun (q.2.1, q.2.2)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [f.nonneg (q.2.1, q.2.2), f.le_one (q.2.1, q.2.2),
        g.nonneg (q.2.1, q.2.2), g.le_one (q.2.1, q.2.2)]
    have h3 : |f.toFun (q.2.2, q.1)| ≤ 1 := by
      rw [abs_of_nonneg (f.nonneg (q.2.2, q.1))]; exact f.le_one (q.2.2, q.1)
    calc |g.toFun (q.1, q.2.1)| * |f.toFun (q.2.1, q.2.2) - g.toFun (q.2.1, q.2.2)| * |f.toFun (q.2.2, q.1)|
        ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hint3 : Integrable t3 μ01cube := by
    have hm1 := g.measurable.comp meas_p12
    have hm2 := g.measurable.comp meas_p23
    have hm3 := (f.measurable.sub g.measurable).comp meas_p31
    refine Integrable.of_bound ((hm1.mul hm2).mul hm3).aestronglyMeasurable 1 (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |g.toFun (q.1, q.2.1)| ≤ 1 := by
      rw [abs_of_nonneg (g.nonneg (q.1, q.2.1))]; exact g.le_one (q.1, q.2.1)
    have h2 : |g.toFun (q.2.1, q.2.2)| ≤ 1 := by
      rw [abs_of_nonneg (g.nonneg (q.2.1, q.2.2))]; exact g.le_one (q.2.1, q.2.2)
    have h3 : |f.toFun (q.2.2, q.1) - g.toFun (q.2.2, q.1)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [f.nonneg (q.2.2, q.1), f.le_one (q.2.2, q.1),
        g.nonneg (q.2.2, q.1), g.le_one (q.2.2, q.1)]
    calc |g.toFun (q.1, q.2.1)| * |g.toFun (q.2.1, q.2.2)| * |f.toFun (q.2.2, q.1) - g.toFun (q.2.2, q.1)|
        ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hint12 : Integrable (fun q => t1 q + t2 q) μ01cube := hint1.add hint2
  rw [hsplit, integral_add hint12 hint3, integral_add hint1 hint2]
  have hb1 : |∫ q, t1 q ∂μ01cube| ≤ cutDist f g := hcycb f f
  have hb2 : |∫ q, t2 q ∂μ01cube| ≤ cutDist f g := by rw [ht2_eq]; exact hcycb f g
  have hb3 : |∫ q, t3 q ∂μ01cube| ≤ cutDist f g := by rw [ht3_eq]; exact hcycb g g
  have hsum : |∫ q, t1 q ∂μ01cube + ∫ q, t2 q ∂μ01cube + ∫ q, t3 q ∂μ01cube| ≤ 3 * cutDist f g := by
    calc |∫ q, t1 q ∂μ01cube + ∫ q, t2 q ∂μ01cube + ∫ q, t3 q ∂μ01cube|
        ≤ |∫ q, t1 q ∂μ01cube + ∫ q, t2 q ∂μ01cube| + |∫ q, t3 q ∂μ01cube| := abs_add_le _ _
      _ ≤ |∫ q, t1 q ∂μ01cube| + |∫ q, t2 q ∂μ01cube| + |∫ q, t3 q ∂μ01cube| := by
          linarith [abs_add_le (∫ q, t1 q ∂μ01cube) (∫ q, t2 q ∂μ01cube)]
      _ ≤ 3 * cutDist f g := by linarith
  linarith

lemma abs_triangleDensity_sub_le_cutMetric (f g : Graphon) :
    |triangleDensity f - triangleDensity g| ≤ (1 / 2 : ℝ) * cutMetric f g := by
  have h : 2 * |triangleDensity f - triangleDensity g| ≤ cutMetric f g := by
    apply le_csInf (cutMetric_set_nonempty f g)
    rintro r ⟨σ, rfl⟩
    rw [← triangleDensity_pullback g σ]
    linarith [abs_triangleDensity_sub_le_cutDist f (g.pullback σ)]
  linarith

lemma triangleDensityQuot_mk (f : Graphon) :
    triangleDensityQuot (toQuot f) = triangleDensity f := by
  dsimp [triangleDensityQuot]
  have h : dist (toQuot (toQuot f).out) (toQuot f) = 0 := by rw [toQuot_out, dist_self]
  rw [dist_toQuot] at h
  have hle := abs_triangleDensity_sub_le_cutMetric (toQuot f).out f
  rw [h, mul_zero, abs_le] at hle
  linarith

lemma abs_triangleDensityQuot_sub_le_dist (w₁ w₂ : GraphonQuot) :
    |triangleDensityQuot w₁ - triangleDensityQuot w₂| ≤ (1 / 2 : ℝ) * dist w₁ w₂ := by
  have h : dist (toQuot w₁.out) (toQuot w₂.out) = dist w₁ w₂ := by
    rw [toQuot_out, toQuot_out]
  rw [← h, dist_toQuot]
  exact abs_triangleDensity_sub_le_cutMetric w₁.out w₂.out

/-- Variational rate function phi(p, t) for t in [0, 1/6) (eq. 4.4). -/
noncomputable def phi (p t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ f : Graphon, t ≤ triangleDensity f ∧ r = IpGraphon p f}

/-- Extended rate function phi_ext(p, t) in EReal: phi(p,t) for t < 1/6, +infty for t >= 1/6. -/
noncomputable def phiExt (p t : ℝ) : EReal :=
  if t < 1 / 6 then (phi p t : EReal) else ⊤

/-- Set F*_{p,t} of minimizers of (4.4) in W. -/
def Fstar (p t : ℝ) : Set Graphon :=
  {f : Graphon | t ≤ triangleDensity f ∧ IpGraphon p f = phi p t}

/-- Image W~*_{p,t} of F*_{p,t} in W~. -/
noncomputable def FstarQuot (p t : ℝ) : Set GraphonQuot :=
  toQuot '' Fstar p t

/-- Number of unordered triangles in a simple graph G on Fin n. -/
noncomputable def triangleCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  letI : DecidablePred (fun t : Fin n × Fin n × Fin n =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1) := Classical.decPred _
  ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1)).card

/-- Extended log-probability (1/n^2) log P(T_{n,p} >= t n^3) in EReal (handling P = 0 as -infty). -/
noncomputable def triangleLogProb (n : ℕ) (p t : ℝ) : EReal :=
  let prob := erProb n p {G | t * (n : ℝ) ^ 3 ≤ (triangleCount G : ℝ)}
  if prob = 0 then (⊥ : EReal) else ((Real.log prob / (n : ℝ) ^ 2 : ℝ) : EReal)

/-- Theorem 4.1 as printed (including finite-n exponential bound for any n >= 1). -/
def claim_3 : Prop :=
  (∀ p : ℝ, 0 < p → p < 1 → ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun n : ℕ => triangleLogProb n p t) atTop (nhds (-phiExt p t))) ∧
  (∀ p : ℝ, 0 < p → p < 1 → ∀ t : ℝ, p ^ 3 / 6 < t → t < 1 / 6 →
    (FstarQuot p t).Nonempty ∧ IsCompact (FstarQuot p t) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      0 < erProb n p {G | t * (n : ℝ) ^ 3 ≤ (triangleCount G : ℝ)} →
      erProb n p {G | ε ≤ Metric.infDist (toQuot (graphToGraphon G)) (FstarQuot p t) ∧
          t * (n : ℝ) ^ 3 ≤ (triangleCount G : ℝ)} /
        erProb n p {G | t * (n : ℝ) ^ 3 ≤ (triangleCount G : ℝ)} ≤
        Real.exp (-C * (n : ℝ) ^ 2)))

/-- Proposition 4.2: properties of the triangle rate function phi(p, t). -/
def claim_4 : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    ContinuousOn (phi p) (Set.Ico 0 (1 / 6)) ∧
    ((∀ t ∈ Set.Icc (0 : ℝ) (p ^ 3 / 6), phi p t = 0) ∧
     StrictMonoOn (phi p) (Set.Ioo (p ^ 3 / 6) (1 / 6)) ∧
     (∀ t s : ℝ, p ^ 3 / 6 < t → t < s → s < 1 / 6 →
       phi p t < (t / s) ^ ((1 : ℝ) / 3) * phi p s)) ∧
    (∀ t : ℝ, p ^ 3 / 6 < t → t < 1 / 6 →
      phi p t = sInf {r : ℝ | ∃ f : Graphon, triangleDensity f = t ∧ r = IpGraphon p f} ∧
      (∀ seq : ℕ → Graphon, (∀ n, t ≤ triangleDensity (seq n)) →
        Tendsto (fun n => IpGraphon p (seq n)) atTop (nhds (phi p t)) →
        Tendsto (fun n => triangleDensity (seq n)) atTop (nhds t)) ∧
      (∀ w ∈ FstarQuot p t, triangleDensityQuot w = t))

/-- Helper lemmas for Proposition 4.2 and Theorem 4.1 refutation. -/
lemma phi_set_nonempty {p t : ℝ} (ht : t ≤ 1 / 6) :
    {r : ℝ | ∃ f : Graphon, t ≤ triangleDensity f ∧ r = IpGraphon p f}.Nonempty := by
  refine ⟨IpGraphon p (constGraphon 1 zero_le_one le_rfl), constGraphon 1 zero_le_one le_rfl, ?_, rfl⟩
  rw [triangleDensity_const]
  linarith

lemma phi_set_bddBelow {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    BddBelow {r : ℝ | ∃ f : Graphon, t ≤ triangleDensity f ∧ r = IpGraphon p f} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨f, _, rfl⟩
  exact IpGraphon_nonneg hp0 hp1 f

lemma phi_le_Ip {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f : Graphon} (hf : t ≤ triangleDensity f) :
    phi p t ≤ IpGraphon p f :=
  csInf_le (phi_set_bddBelow hp0 hp1) ⟨f, hf, rfl⟩

lemma phi_nonneg {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : t ≤ 1 / 6) : 0 ≤ phi p t :=
  le_csInf (phi_set_nonempty ht) (by rintro _ ⟨f, _, rfl⟩; exact IpGraphon_nonneg hp0 hp1 f)

lemma phi_mono {p t₁ t₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1 / 6) :
    phi p t₁ ≤ phi p t₂ := by
  apply csInf_le_csInf (phi_set_bddBelow hp0 hp1) (phi_set_nonempty ht₂)
  rintro r ⟨f, hf, rfl⟩
  exact ⟨f, ht.trans hf, rfl⟩

lemma phi_eq_zero_of_le {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : t ≤ p ^ 3 / 6) :
    phi p t = 0 := by
  have ht16 : t ≤ 1 / 6 := ht.trans (by nlinarith [pow_pos hp0 3, sq_nonneg p])
  apply le_antisymm _ (phi_nonneg hp0 hp1 ht16)
  have hf : t ≤ triangleDensity (constGraphon p hp0.le hp1.le) := by
    rw [triangleDensity_const]; exact ht
  calc phi p t ≤ IpGraphon p (constGraphon p hp0.le hp1.le) := phi_le_Ip hp0 hp1 hf
    _ = 0 := by rw [IpGraphon_const, ipScalar_self hp0 hp1]

lemma abs_triangleDensity_sub_le_L1 (f g : Graphon) :
    |triangleDensity f - triangleDensity g| ≤ (1 / 2 : ℝ) * ∫ z, |f.toFun z - g.toFun z| ∂μ01sq := by
  calc |triangleDensity f - triangleDensity g|
      ≤ (1 / 2 : ℝ) * cutDist f g := abs_triangleDensity_sub_le_cutDist f g
    _ ≤ (1 / 2 : ℝ) * ∫ z, |f.toFun z - g.toFun z| ∂μ01sq := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply csSup_le (cutDist_set_nonempty f g)
        rintro r ⟨S, T, hS, hT, rfl⟩
        calc |∫ p in S ×ˢ T, (f.toFun p - g.toFun p) ∂μ01sq|
            ≤ ∫ p in S ×ˢ T, |f.toFun p - g.toFun p| ∂μ01sq := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (μ := μ01sq.restrict (S ×ˢ T)) (fun p => f.toFun p - g.toFun p)
          _ ≤ ∫ p, |f.toFun p - g.toFun p| ∂μ01sq :=
              setIntegral_le_integral (f.integrable_sub g).abs (Eventually.of_forall (fun _ => abs_nonneg _))

lemma phi_pos_of_gt {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : p ^ 3 / 6 < t) (ht16 : t ≤ 1 / 6) :
    0 < phi p t := by
  have hlb : 4 * (t - p ^ 3 / 6) ^ 2 ≤ phi p t := by
    apply le_csInf (phi_set_nonempty ht16)
    rintro _ ⟨f, hf, rfl⟩
    let cp := constGraphon p hp0.le hp1.le
    have hL1 : t - p ^ 3 / 6 ≤ (1 / 2 : ℝ) * ∫ z, |f.toFun z - p| ∂μ01sq := by
      have h1 := abs_triangleDensity_sub_le_L1 f cp
      rw [triangleDensity_const] at h1
      have : t - p ^ 3 / 6 ≤ |triangleDensity f - p ^ 3 / 6| :=
        (by linarith : t - p ^ 3 / 6 ≤ triangleDensity f - p ^ 3 / 6).trans (le_abs_self _)
      simpa [cp, constGraphon] using this.trans h1
    have hCS : (∫ z, |f.toFun z - p| ∂μ01sq) ^ 2 ≤ ∫ z, (f.toFun z - p) ^ 2 ∂μ01sq := by
      -- E[|X|]^2 <= E[X^2] via E[(|X| - E[|X|])^2] >= 0
      set m := ∫ z, |f.toFun z - p| ∂μ01sq
      have hint1 : Integrable (fun z => |f.toFun z - p|) μ01sq := (f.integrable.sub (integrable_const p)).abs
      have hint2 : Integrable (fun z => (f.toFun z - p) ^ 2) μ01sq := by
        refine Integrable.of_bound ((f.measurable.sub measurable_const).pow_const 2).aestronglyMeasurable 1
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have habs : |f.toFun z - p| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [f.nonneg z, f.le_one z]
        nlinarith [sq_abs (f.toFun z - p), abs_nonneg (f.toFun z - p)]
      have hint12 : Integrable (fun z => (f.toFun z - p) ^ 2 - 2 * m * |f.toFun z - p|) μ01sq :=
        hint2.sub (hint1.const_mul (2 * m))
      have hnn : 0 ≤ ∫ z, (|f.toFun z - p| - m) ^ 2 ∂μ01sq :=
        integral_nonneg (fun z => sq_nonneg _)
      have hexp : (fun z => (|f.toFun z - p| - m) ^ 2) =
          fun z => ((f.toFun z - p) ^ 2 - 2 * m * |f.toFun z - p|) + m ^ 2 := by
        ext z; rw [sub_sq, sq_abs]; ring
      rw [hexp, integral_add hint12 (integrable_const (m ^ 2)),
          integral_sub hint2 (hint1.const_mul (2 * m)), integral_const_mul, integral_const] at hnn
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hnn
      dsimp [m] at hnn ⊢
      linarith
    have hPinsker : ∫ z, (f.toFun z - p) ^ 2 ∂μ01sq ≤ IpGraphon p f := by
      have hint2 : Integrable (fun z => (f.toFun z - p) ^ 2) μ01sq := by
        refine Integrable.of_bound ((f.measurable.sub measurable_const).pow_const 2).aestronglyMeasurable 1
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have habs : |f.toFun z - p| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [f.nonneg z, f.le_one z]
        nlinarith [sq_abs (f.toFun z - p), abs_nonneg (f.toFun z - p)]
      exact integral_mono hint2 (IpGraphon_integrable hp0 hp1 f)
        (fun z => ipScalar_ge_sq hp0 hp1 (f.nonneg z) (f.le_one z))
    nlinarith [sub_pos.mpr ht]
  have hpos : 0 < 4 * (t - p ^ 3 / 6) ^ 2 := by positivity [sub_pos.mpr ht]
  linarith

def mixOne (f : Graphon) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : Graphon where
  toFun := fun z => f.toFun z + δ * (1 - f.toFun z)
  measurable := f.measurable.add (measurable_const.mul (measurable_const.sub f.measurable))
  symm := fun x y => by simp [f.symm x y]
  nonneg := fun z => by nlinarith [f.nonneg z, f.le_one z]
  le_one := fun z => by nlinarith [f.nonneg z, f.le_one z]

def mixP (f : Graphon) (p δ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : Graphon where
  toFun := fun z => (1 - δ) * f.toFun z + δ * p
  measurable := (measurable_const.mul f.measurable).add measurable_const
  symm := fun x y => by simp [f.symm x y]
  nonneg := fun z => by nlinarith [f.nonneg z]
  le_one := fun z => by nlinarith [f.le_one z]

lemma triangleDensity_mixOne_ge (f : Graphon) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    triangleDensity f * (1 - δ ^ 3) + δ ^ 3 / 6 ≤ triangleDensity (mixOne f δ hδ0 hδ1) := by
  dsimp [triangleDensity, mixOne]
  have hpw : ∀ q : UnitI × UnitI × UnitI,
      (f.toFun (q.1, q.2.1) * f.toFun (q.2.1, q.2.2) * f.toFun (q.2.2, q.1)) * (1 - δ ^ 3) + δ ^ 3 ≤
      (f.toFun (q.1, q.2.1) + δ * (1 - f.toFun (q.1, q.2.1))) *
      (f.toFun (q.2.1, q.2.2) + δ * (1 - f.toFun (q.2.1, q.2.2))) *
      (f.toFun (q.2.2, q.1) + δ * (1 - f.toFun (q.2.2, q.1))) := by
    intro q
    set a := f.toFun (q.1, q.2.1)
    set b := f.toFun (q.2.1, q.2.2)
    set c := f.toFun (q.2.2, q.1)
    have ha0 : 0 ≤ a := f.nonneg _
    have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr (f.le_one _)
    have hb0 : 0 ≤ b := f.nonneg _
    have hb1 : 0 ≤ 1 - b := sub_nonneg.mpr (f.le_one _)
    have hc0 : 0 ≤ c := f.nonneg _
    have hc1 : 0 ≤ 1 - c := sub_nonneg.mpr (f.le_one _)
    have hδ2 : δ ^ 2 ≤ δ := by nlinarith
    have hδ32 : δ ^ 3 ≤ δ ^ 2 := by nlinarith
    have hδ3 : δ ^ 3 ≤ δ := hδ32.trans hδ2
    have h1 : 0 ≤ (1 - a) * b * c + (1 - b) * a * c + (1 - c) * a * b := by positivity
    have h2 : 0 ≤ (1 - a) * (1 - b) * c + (1 - a) * (1 - c) * b + (1 - b) * (1 - c) * a := by positivity
    have hdiff :
        (a + δ * (1 - a)) * (b + δ * (1 - b)) * (c + δ * (1 - c)) -
        (a * b * c * (1 - δ ^ 3) + δ ^ 3) =
        (δ - δ ^ 3) * ((1 - a) * b * c + (1 - b) * a * c + (1 - c) * a * b) +
        (δ ^ 2 - δ ^ 3) * ((1 - a) * (1 - b) * c + (1 - a) * (1 - c) * b + (1 - b) * (1 - c) * a) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hδ3) h1, mul_nonneg (sub_nonneg.mpr hδ32) h2]
  have hint := integral_mono (((triangleDensity_integrable f).mul_const (1 - δ ^ 3)).add (integrable_const (δ ^ 3)))
    (triangleDensity_integrable (mixOne f δ hδ0 hδ1)) hpw
  simp only [Pi.add_apply] at hint
  rw [integral_add ((triangleDensity_integrable f).mul_const _) (integrable_const _),
      integral_mul_const, integral_const] at hint
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint
  dsimp [mixOne] at hint
  linarith

lemma triangleDensity_mixP_ge (f : Graphon) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - δ) ^ 3 * triangleDensity f + δ ^ 3 * (p ^ 3 / 6) ≤
      triangleDensity (mixP f p δ hp0 hp1 hδ0 hδ1) := by
  dsimp [triangleDensity, mixP]
  have hpw : ∀ q : UnitI × UnitI × UnitI,
      (1 - δ) ^ 3 * (f.toFun (q.1, q.2.1) * f.toFun (q.2.1, q.2.2) * f.toFun (q.2.2, q.1)) +
        δ ^ 3 * p ^ 3 ≤
      ((1 - δ) * f.toFun (q.1, q.2.1) + δ * p) *
      ((1 - δ) * f.toFun (q.2.1, q.2.2) + δ * p) *
      ((1 - δ) * f.toFun (q.2.2, q.1) + δ * p) := by
    intro q
    set a := f.toFun (q.1, q.2.1)
    set b := f.toFun (q.2.1, q.2.2)
    set c := f.toFun (q.2.2, q.1)
    have ha0 : 0 ≤ a := f.nonneg _
    have hb0 : 0 ≤ b := f.nonneg _
    have hc0 : 0 ≤ c := f.nonneg _
    have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
    have hdiff :
        ((1 - δ) * a + δ * p) * ((1 - δ) * b + δ * p) * ((1 - δ) * c + δ * p) -
        ((1 - δ) ^ 3 * (a * b * c) + δ ^ 3 * p ^ 3) =
        (1 - δ) ^ 2 * δ * p * (a * b + b * c + c * a) + (1 - δ) * δ ^ 2 * p ^ 2 * (a + b + c) := by ring
    have hpos : 0 ≤ (1 - δ) ^ 2 * δ * p * (a * b + b * c + c * a) +
        (1 - δ) * δ ^ 2 * p ^ 2 * (a + b + c) := by positivity
    linarith
  have hint := integral_mono (((triangleDensity_integrable f).const_mul ((1 - δ) ^ 3)).add (integrable_const (δ ^ 3 * p ^ 3)))
    (triangleDensity_integrable (mixP f p δ hp0 hp1 hδ0 hδ1)) hpw
  simp only [Pi.add_apply] at hint
  rw [integral_add ((triangleDensity_integrable f).const_mul _) (integrable_const _),
      integral_const_mul, integral_const] at hint
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint
  dsimp [mixP] at hint
  linarith

lemma IpGraphon_mixP_le (f : Graphon) {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IpGraphon p (mixP f p δ hp0.le hp1.le hδ0 hδ1) ≤ (1 - δ) * IpGraphon p f := by
  dsimp [IpGraphon, mixP]
  rw [← integral_const_mul]
  refine integral_mono (IpGraphon_integrable hp0 hp1 (mixP f p δ hp0.le hp1.le hδ0 hδ1))
    ((IpGraphon_integrable hp0 hp1 f).const_mul (1 - δ)) (fun z => ?_)
  have hconv := ipScalar_convexOn hp0 hp1
  have h := hconv.2 ⟨f.nonneg z, f.le_one z⟩ ⟨hp0.le, hp1.le⟩ (sub_nonneg.mpr hδ1) hδ0 (by ring)
  simp only [smul_eq_mul, ipScalar_self hp0 hp1, mul_zero, add_zero] at h
  exact h

lemma continuousOn_triangleDensity_mixP (f : Graphon) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ContinuousOn (fun δ : ℝ =>
      if h : 0 ≤ δ ∧ δ ≤ 1 then triangleDensity (mixP f p δ hp0 hp1 h.1 h.2) else 0) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro δ hδ ε hε
  refine ⟨ε, hε, fun δ' hδ' hdist => ?_⟩
  simp only [hδ.1, hδ.2, hδ'.1, hδ'.2, and_self, ↓reduceDIte]
  rw [Real.dist_eq] at hdist ⊢
  have h1 := abs_triangleDensity_sub_le_L1 (mixP f p δ' hp0 hp1 hδ'.1 hδ'.2) (mixP f p δ hp0 hp1 hδ.1 hδ.2)
  have h2 : ∫ z, |(mixP f p δ' hp0 hp1 hδ'.1 hδ'.2).toFun z - (mixP f p δ hp0 hp1 hδ.1 hδ.2).toFun z| ∂μ01sq ≤
      |δ' - δ| := by
    calc ∫ z, |(mixP f p δ' hp0 hp1 hδ'.1 hδ'.2).toFun z - (mixP f p δ hp0 hp1 hδ.1 hδ.2).toFun z| ∂μ01sq
        ≤ ∫ _z, |δ' - δ| ∂μ01sq := by
          refine integral_mono (((mixP f p δ' hp0 hp1 hδ'.1 hδ'.2).integrable_sub _).abs) (integrable_const _) (fun z => ?_)
          dsimp [mixP]
          have halg : ((1 - δ') * f.toFun z + δ' * p) - ((1 - δ) * f.toFun z + δ * p) =
              (δ' - δ) * (p - f.toFun z) := by ring
          rw [halg, abs_mul]
          have hpf : |p - f.toFun z| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [f.nonneg z, f.le_one z]
          nlinarith [abs_nonneg (δ' - δ)]
      _ = |δ' - δ| := by simp
  linarith

theorem prove_claim_4 : claim_4 := by
  intro p hp0 hp1
  -- Part (ii) strict scaling inequality first (helps everywhere)
  have hscale : ∀ t s : ℝ, p ^ 3 / 6 < t → t < s → s < 1 / 6 →
      phi p t < (t / s) ^ ((1 : ℝ) / 3) * phi p s := by
    intro t s hpt hts hs16
    have hp3 : 0 < p ^ 3 / 6 := by positivity
    have ht0 : 0 < t := hp3.trans hpt
    have hs0 : 0 < s := ht0.trans hts
    let g : ℝ → ℝ := fun δ => (1 - δ) ^ 3 * s + δ ^ 3 * (p ^ 3 / 6)
    set δ0 : ℝ := 1 - (t / s) ^ ((1 : ℝ) / 3)
    have hts_pos : 0 < t / s := div_pos ht0 hs0
    have hts_lt1 : t / s < 1 := (div_lt_one hs0).mpr hts
    have hpow_lt1 : (t / s) ^ ((1 : ℝ) / 3) < 1 := Real.rpow_lt_one hts_pos.le hts_lt1 (by norm_num)
    have hpow_pos : 0 < (t / s) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hts_pos _
    have hδ0_pos : 0 < δ0 := sub_pos.mpr hpow_lt1
    have hδ0_lt1 : δ0 < 1 := by linarith
    have hg_δ0 : t < g δ0 := by
      dsimp [g]
      have h1δ : 1 - δ0 = (t / s) ^ ((1 : ℝ) / 3) := by dsimp [δ0]; ring
      rw [h1δ, ← Real.rpow_natCast, ← Real.rpow_mul hts_pos.le,
          show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one, div_mul_cancel₀ _ hs0.ne']
      have : 0 < δ0 ^ 3 * (p ^ 3 / 6) := by positivity
      linarith
    have hg_1 : g 1 < t := by simpa [g] using hpt
    have hcont : ContinuousOn g (Set.Icc δ0 1) := by dsimp [g]; fun_prop
    have hivt := intermediate_value_Icc' hδ0_lt1.le hcont
    have htmem : t ∈ Set.Icc (g 1) (g δ0) := ⟨hg_1.le, hg_δ0.le⟩
    rcases hivt htmem with ⟨δ', hδ'mem, hgδ'⟩
    have hgδ'_eq : (1 - δ') ^ 3 * s + δ' ^ 3 * (p ^ 3 / 6) = t := hgδ'
    have hδ'_gt : δ0 < δ' := by
      refine lt_of_le_of_ne hδ'mem.1 ?_
      intro heq; rw [← heq] at hgδ'; linarith
    have hδ'0 : 0 ≤ δ' := hδ0_pos.le.trans hδ'mem.1
    have hδ'1 : δ' ≤ 1 := hδ'mem.2
    have hle : phi p t ≤ (1 - δ') * phi p s := by
      have h1δ_pos : 0 < 1 - δ' := by
        have hlt1 : δ' < 1 := by
          refine lt_of_le_of_ne hδ'1 ?_
          intro heq; rw [heq] at hgδ'; linarith
        linarith
      have hdiv : phi p t / (1 - δ') ≤ phi p s := by
        apply le_csInf (phi_set_nonempty hs16.le)
        rintro _ ⟨f, hf, rfl⟩
        have hTf : t ≤ triangleDensity (mixP f p δ' hp0.le hp1.le hδ'0 hδ'1) := by
          have h1 := triangleDensity_mixP_ge f hp0.le hp1.le hδ'0 hδ'1
          have h2 : (1 - δ') ^ 3 * s ≤ (1 - δ') ^ 3 * triangleDensity f :=
            mul_le_mul_of_nonneg_left hf (by positivity)
          linarith
        have hI := IpGraphon_mixP_le f hp0 hp1 hδ'0 hδ'1
        have hphi := phi_le_Ip hp0 hp1 hTf
        rw [div_le_iff₀ h1δ_pos]
        linarith
      rw [mul_comm]
      exact (div_le_iff₀ h1δ_pos).mp hdiv
    have hphis_pos : 0 < phi p s := phi_pos_of_gt hp0 hp1 (hpt.trans hts) hs16.le
    have h1δ_lt : 1 - δ' < (t / s) ^ ((1 : ℝ) / 3) := by linarith
    exact hle.trans_lt (mul_lt_mul_of_pos_right h1δ_lt hphis_pos)
  have hstrict : StrictMonoOn (phi p) (Set.Ioo (p ^ 3 / 6) (1 / 6)) := by
    intro t ht s hs hts
    have hsc := hscale t s ht.1 hts hs.2
    have ht0 : 0 < t := (by positivity : (0 : ℝ) < p ^ 3 / 6).trans ht.1
    have hs0 : 0 < s := ht0.trans hts
    have hpow : (t / s) ^ ((1 : ℝ) / 3) < 1 :=
      Real.rpow_lt_one (div_nonneg ht0.le hs0.le) ((div_lt_one hs0).mpr hts) (by norm_num)
    have hphis_pos : 0 < phi p s := phi_pos_of_gt hp0 hp1 hs.1 hs.2.le
    nlinarith
  -- Part (i): continuity on [0, 1/6)
  have hcont_phi : ContinuousOn (phi p) (Set.Ico 0 (1 / 6)) := by
    have hunif : UniformContinuousOn (ipScalar p) (Set.Icc 0 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_ipScalar hp0 hp1)
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    rw [Metric.uniformContinuousOn_iff] at hunif
    rcases hunif (ε / 2) (by linarith) with ⟨η, hη, hηstep⟩
    set δ0 := min (η / 2) (1 / 2)
    have hδ0_pos : 0 < δ0 := lt_min (half_pos hη) (by norm_num)
    have hδ0_lt1 : δ0 < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδ0_ltη : δ0 < η := (min_le_left _ _).trans_lt (half_lt_self hη)
    have htgap : 0 < 1 / 6 - t := sub_pos.mpr ht.2
    set r := min (δ0 ^ 3 * (1 / 6 - t) / 2) ((1 / 6 - t) / 2)
    have hr_pos : 0 < r := lt_min (by positivity) (by linarith)
    refine ⟨r, hr_pos, fun s hs hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hmix_diff : ∀ (f : Graphon) {δ : ℝ} (hδ0' : 0 ≤ δ) (hδ1' : δ ≤ 1), δ < η →
        |IpGraphon p (mixOne f δ hδ0' hδ1') - IpGraphon p f| ≤ ε / 2 := by
      intro f δ hδ0' hδ1' hδη
      dsimp [IpGraphon]
      rw [← integral_sub (IpGraphon_integrable hp0 hp1 (mixOne f δ hδ0' hδ1'))
            (IpGraphon_integrable hp0 hp1 f)]
      calc |∫ z, (ipScalar p ((mixOne f δ hδ0' hδ1').toFun z) - ipScalar p (f.toFun z)) ∂μ01sq|
          ≤ ∫ z, |ipScalar p ((mixOne f δ hδ0' hδ1').toFun z) - ipScalar p (f.toFun z)| ∂μ01sq := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := μ01sq)
                (fun z => ipScalar p ((mixOne f δ hδ0' hδ1').toFun z) - ipScalar p (f.toFun z))
        _ ≤ ∫ _z, (ε / 2) ∂μ01sq := by
            refine integral_mono
              ((IpGraphon_integrable hp0 hp1 (mixOne f δ hδ0' hδ1')).sub (IpGraphon_integrable hp0 hp1 f)).abs
              (integrable_const _) (fun z => ?_)
            dsimp [mixOne]
            have hd : dist (f.toFun z + δ * (1 - f.toFun z)) (f.toFun z) < η := by
              rw [Real.dist_eq]
              have : f.toFun z + δ * (1 - f.toFun z) - f.toFun z = δ * (1 - f.toFun z) := by ring
              rw [this, abs_of_nonneg (mul_nonneg hδ0' (sub_nonneg.mpr (f.le_one z)))]
              nlinarith [f.nonneg z]
            have := hηstep (f.toFun z + δ * (1 - f.toFun z))
              ⟨by nlinarith [f.nonneg z, f.le_one z], by nlinarith [f.nonneg z, f.le_one z]⟩
              (f.toFun z) ⟨f.nonneg z, f.le_one z⟩ hd
            exact (Real.dist_eq _ _ ▸ this).le
        _ = ε / 2 := by simp [Measure.real]
    have hstep_up : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b < 1 / 6 →
        b - a ≤ δ0 ^ 3 * (1 / 6 - a) → phi p b - phi p a ≤ ε / 2 := by
      intro a b _ hab hb16 hba
      have hle : phi p b - ε / 2 ≤ phi p a := by
        apply le_csInf (phi_set_nonempty (hab.trans hb16.le))
        rintro _ ⟨f, hf, rfl⟩
        have hTf : b ≤ triangleDensity (mixOne f δ0 hδ0_pos.le hδ0_lt1.le) := by
          have h1 := triangleDensity_mixOne_ge f hδ0_pos.le hδ0_lt1.le
          have h1δ : 0 ≤ 1 - δ0 ^ 3 := by nlinarith [pow_pos hδ0_pos 2]
          have h2 : a * (1 - δ0 ^ 3) ≤ triangleDensity f * (1 - δ0 ^ 3) :=
            mul_le_mul_of_nonneg_right hf h1δ
          linarith
        have hphi := phi_le_Ip hp0 hp1 hTf
        have hd := (abs_le.mp (hmix_diff f hδ0_pos.le hδ0_lt1.le hδ0_ltη)).2
        linarith
      linarith
    have hr1 : r ≤ δ0 ^ 3 * (1 / 6 - t) / 2 := min_le_left _ _
    rcases le_total t s with hts | hst
    · have hmono : phi p t ≤ phi p s := phi_mono hp0 hp1 hts hs.2.le
      rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
      have hdiff : s - t ≤ δ0 ^ 3 * (1 / 6 - t) := by
        have h1 : s - t < r := by rwa [abs_of_nonneg (sub_nonneg.mpr hts)] at hdist
        have h2 : 0 ≤ δ0 ^ 3 * (1 / 6 - t) := by positivity
        linarith
      have hup := hstep_up ht.1 hts hs.2 hdiff
      linarith
    · have hmono : phi p s ≤ phi p t := phi_mono hp0 hp1 hst ht.2.le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]
      have hdiff : t - s ≤ δ0 ^ 3 * (1 / 6 - s) := by
        have h1 : t - s < r := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hdist
        have h2 : δ0 ^ 3 * (1 / 6 - t) ≤ δ0 ^ 3 * (1 / 6 - s) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h3 : 0 ≤ δ0 ^ 3 * (1 / 6 - t) := by positivity
        linarith
      have hup := hstep_up hs.1 hst ht.2 hdiff
      linarith
  -- Part (iii)
  have hpart3 : ∀ t : ℝ, p ^ 3 / 6 < t → t < 1 / 6 →
      phi p t = sInf {r : ℝ | ∃ f : Graphon, triangleDensity f = t ∧ r = IpGraphon p f} ∧
      (∀ seq : ℕ → Graphon, (∀ n, t ≤ triangleDensity (seq n)) →
        Tendsto (fun n => IpGraphon p (seq n)) atTop (nhds (phi p t)) →
        Tendsto (fun n => triangleDensity (seq n)) atTop (nhds t)) ∧
      (∀ w ∈ FstarQuot p t, triangleDensityQuot w = t) := by
    intro t hpt ht16
    have hex_delta : ∀ f : Graphon, t ≤ triangleDensity f →
        ∃ δ : ℝ, ∃ (h0 : 0 ≤ δ) (h1 : δ ≤ 1),
          triangleDensity (mixP f p δ hp0.le hp1.le h0 h1) = t := by
      intro f hf
      let g : ℝ → ℝ := fun δ =>
        if h : 0 ≤ δ ∧ δ ≤ 1 then triangleDensity (mixP f p δ hp0.le hp1.le h.1 h.2) else 0
      have hg0 : g 0 = triangleDensity f := by
        simp only [g, le_rfl, zero_le_one, and_self, ↓reduceDIte]
        have : mixP f p 0 hp0.le hp1.le le_rfl zero_le_one = f := by
          cases f; simp [mixP]
        rw [this]
      have hg1 : g 1 = p ^ 3 / 6 := by
        simp only [g, zero_le_one, le_rfl, and_self, ↓reduceDIte]
        have : mixP f p 1 hp0.le hp1.le zero_le_one le_rfl = constGraphon p hp0.le hp1.le := by
          simp [mixP, constGraphon]
        rw [this, triangleDensity_const]
      have hcontg : ContinuousOn g (Set.Icc 0 1) := continuousOn_triangleDensity_mixP f hp0.le hp1.le
      have hivt := intermediate_value_Icc' zero_le_one hcontg
      have htmem : t ∈ Set.Icc (g 1) (g 0) := ⟨by rw [hg1]; exact hpt.le, by rw [hg0]; exact hf⟩
      rcases hivt htmem with ⟨δ, hδ, hval⟩
      refine ⟨δ, hδ.1, hδ.2, ?_⟩
      simpa only [g, hδ.1, hδ.2, and_self, ↓reduceDIte] using hval
    have hrep : phi p t = sInf {r : ℝ | ∃ f : Graphon, triangleDensity f = t ∧ r = IpGraphon p f} := by
      apply le_antisymm
      · apply csInf_le_csInf (phi_set_bddBelow hp0 hp1)
        · rcases hex_delta (constGraphon 1 zero_le_one le_rfl) (by rw [triangleDensity_const]; linarith) with
            ⟨δ, h0, h1, hT⟩
          exact ⟨_, mixP _ p δ hp0.le hp1.le h0 h1, hT, rfl⟩
        · rintro r ⟨f, hf, rfl⟩; exact ⟨f, hf.ge, rfl⟩
      · apply le_csInf (phi_set_nonempty ht16.le)
        rintro _ ⟨f, hf, rfl⟩
        rcases hex_delta f hf with ⟨δ, h0, h1, hT⟩
        have hle : sInf {r : ℝ | ∃ g : Graphon, triangleDensity g = t ∧ r = IpGraphon p g} ≤
            IpGraphon p (mixP f p δ hp0.le hp1.le h0 h1) := by
          apply csInf_le
          · refine ⟨0, ?_⟩; rintro _ ⟨g, _, rfl⟩; exact IpGraphon_nonneg hp0 hp1 g
          · exact ⟨mixP f p δ hp0.le hp1.le h0 h1, hT, rfl⟩
        have hI := IpGraphon_mixP_le f hp0 hp1 h0 h1
        have hnn := IpGraphon_nonneg hp0 hp1 f
        nlinarith
    have hseq : ∀ seq : ℕ → Graphon, (∀ n, t ≤ triangleDensity (seq n)) →
        Tendsto (fun n => IpGraphon p (seq n)) atTop (nhds (phi p t)) →
        Tendsto (fun n => triangleDensity (seq n)) atTop (nhds t) := by
      intro seq hseqT hseqI
      choose δ hδ0 hδ1 hTδ using fun n => hex_delta (seq n) (hseqT n)
      have hphi_pos : 0 < phi p t := phi_pos_of_gt hp0 hp1 hpt ht16.le
      have hδ_le : ∀ n, δ n * IpGraphon p (seq n) ≤ IpGraphon p (seq n) - phi p t := by
        intro n
        have h1 : phi p t ≤ IpGraphon p (mixP (seq n) p (δ n) hp0.le hp1.le (hδ0 n) (hδ1 n)) :=
          phi_le_Ip hp0 hp1 (hTδ n).ge
        have h2 := IpGraphon_mixP_le (seq n) hp0 hp1 (hδ0 n) (hδ1 n)
        linarith
      have hδ_tend : Tendsto δ atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hev : ∀ᶠ n in atTop, IpGraphon p (seq n) - phi p t < ε * (phi p t / 2) ∧
            phi p t / 2 < IpGraphon p (seq n) := by
          have h1 := hseqI.eventually (Iio_mem_nhds (by linarith [mul_pos hε (half_pos hphi_pos)] :
            phi p t < phi p t + ε * (phi p t / 2)))
          have h2 := hseqI.eventually (Ioi_mem_nhds (half_lt_self hphi_pos))
          filter_upwards [h1, h2] with n hn1 hn2
          exact ⟨by linarith, hn2⟩
        rcases eventually_atTop.mp hev with ⟨N, hN⟩
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ0 n)]
        have ⟨ha, hb⟩ := hN n hn
        have hc := hδ_le n
        nlinarith [hδ0 n]
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases (Metric.tendsto_atTop.mp hδ_tend) (2 * ε) (by linarith) with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have h1 := abs_triangleDensity_sub_le_L1 (seq n) (mixP (seq n) p (δ n) hp0.le hp1.le (hδ0 n) (hδ1 n))
      rw [hTδ n] at h1
      have h2 : ∫ z, |(seq n).toFun z - (mixP (seq n) p (δ n) hp0.le hp1.le (hδ0 n) (hδ1 n)).toFun z| ∂μ01sq ≤
          δ n := by
        calc ∫ z, |(seq n).toFun z - (mixP (seq n) p (δ n) hp0.le hp1.le (hδ0 n) (hδ1 n)).toFun z| ∂μ01sq
            ≤ ∫ _z, δ n ∂μ01sq := by
              refine integral_mono ((seq n).integrable_sub _).abs (integrable_const _) (fun z => ?_)
              dsimp [mixP]
              have halg : (seq n).toFun z - ((1 - δ n) * (seq n).toFun z + δ n * p) =
                  δ n * ((seq n).toFun z - p) := by ring
              rw [halg, abs_mul, abs_of_nonneg (hδ0 n)]
              have habs : |(seq n).toFun z - p| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith [(seq n).nonneg z, (seq n).le_one z]
              nlinarith [hδ0 n]
          _ = δ n := by simp
      have hδn := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ0 n)] at hδn
      linarith
    have hFstarT : ∀ w ∈ FstarQuot p t, triangleDensityQuot w = t := by
      rintro _ ⟨f, ⟨hfT, hfI⟩, rfl⟩
      rw [triangleDensityQuot_mk]
      have htend := hseq (fun _ => f) (fun _ => hfT) (by simpa [hfI] using tendsto_const_nhds)
      exact tendsto_nhds_unique tendsto_const_nhds htend
    exact ⟨hrep, hseq, hFstarT⟩
  exact ⟨hcont_phi, ⟨fun t ht => phi_eq_zero_of_le hp0 hp1 ht.2, hstrict, hscale⟩, hpart3⟩

lemma graphToGraphon_triangleDensity_fin3_top :
    triangleDensity (graphToGraphon (⊤ : SimpleGraph (Fin 3))) = 1 / 27 := by
  let J : Fin 3 → Set UnitI := fun i =>
    {x : UnitI | (i : ℝ) / 3 < (x : ℝ) ∧ (x : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / 3}
  have hJm : ∀ i : Fin 3, MeasurableSet (J i) :=
    fun i => measurableSet_Ioc.preimage measurable_subtype_coe
  have hJvol : ∀ i : Fin 3, μ01 (J i) = ENNReal.ofReal (1 / 3) := by
    intro i
    fin_cases i
    · change μ01 (J 0) = ENNReal.ofReal (1 / 3)
      have h := μ01_Ioc (a := 0) (b := 1 / 3) le_rfl (by norm_num) (by norm_num)
      rw [show (1 / 3 : ℝ) - 0 = 1 / 3 by norm_num] at h
      have hset : J 0 = {x : UnitI | (0 : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ 1 / 3} := by
        ext x; simp only [J, Set.mem_setOf_eq, Fin.val_zero]; norm_num
      rw [hset]; exact h
    · change μ01 (J 1) = ENNReal.ofReal (1 / 3)
      have h := μ01_Ioc (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
      rw [show (2 / 3 : ℝ) - 1 / 3 = 1 / 3 by norm_num] at h
      have hset : J 1 = {x : UnitI | (1 / 3 : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ 2 / 3} := by
        ext x; simp only [J, Set.mem_setOf_eq, Fin.val_one]; norm_num
      rw [hset]; exact h
    · change μ01 (J 2) = ENNReal.ofReal (1 / 3)
      have h := μ01_Ioc (a := 2 / 3) (b := 1) (by norm_num) (by norm_num) le_rfl
      rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at h
      have hset : J 2 = {x : UnitI | (2 / 3 : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ 1} := by
        ext x; simp only [J, Set.mem_setOf_eq, Fin.val_two]; norm_num
      rw [hset]; exact h
  have hJdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (J i) (J j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    fin_cases i <;> fin_cases j <;> simp_all [J] <;> linarith
  let S : Finset (Fin 3 × Fin 3 × Fin 3) :=
    (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).filter
      (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1)
  have hScard : S.card = 6 := by decide
  have hfun : (fun q : UnitI × UnitI × UnitI =>
      (graphToGraphon (⊤ : SimpleGraph (Fin 3))).toFun (q.1, q.2.1) *
      (graphToGraphon (⊤ : SimpleGraph (Fin 3))).toFun (q.2.1, q.2.2) *
      (graphToGraphon (⊤ : SimpleGraph (Fin 3))).toFun (q.2.2, q.1)) =
      fun q => ∑ t ∈ S, (J t.1 ×ˢ (J t.2.1 ×ˢ J t.2.2)).indicator (fun _ => (1 : ℝ)) q := by
    ext ⟨x, y, z⟩
    classical
    have hmem_pair : ∀ a b : UnitI,
        (graphToGraphon (⊤ : SimpleGraph (Fin 3))).toFun (a, b) =
        if ∃ i j : Fin 3, a ∈ J i ∧ b ∈ J j ∧ i ≠ j then 1 else 0 := by
      intro a b
      simp only [graphToGraphon, SimpleGraph.top_adj, Nat.cast_ofNat]
      have hiff : (∃ i j : Fin 3, (i : ℝ) / 3 < (a : ℝ) ∧ (a : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / 3 ∧
          (j : ℝ) / 3 < (b : ℝ) ∧ (b : ℝ) ≤ ((j : ℕ) + 1 : ℝ) / 3 ∧ i ≠ j) ↔
          (∃ i j : Fin 3, a ∈ J i ∧ b ∈ J j ∧ i ≠ j) := by
        simp only [J, Set.mem_setOf_eq, and_assoc]
      by_cases h : ∃ i j : Fin 3, a ∈ J i ∧ b ∈ J j ∧ i ≠ j
      · have h' := hiff.mpr h
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ ∃ i j : Fin 3, (i : ℝ) / 3 < (a : ℝ) ∧ (a : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / 3 ∧
            (j : ℝ) / 3 < (b : ℝ) ∧ (b : ℝ) ≤ ((j : ℕ) + 1 : ℝ) / 3 ∧ i ≠ j := mt hiff.mp h
        simp only [h, h', ↓reduceIte]
    rw [hmem_pair x y, hmem_pair y z, hmem_pair z x]
    by_cases h1 : ∃ i j k : Fin 3, x ∈ J i ∧ y ∈ J j ∧ z ∈ J k ∧ i ≠ j ∧ j ≠ k ∧ k ≠ i
    · rcases h1 with ⟨i, j, k, hxi, hyj, hzk, hij, hjk, hki⟩
      have ha : ∃ a b : Fin 3, x ∈ J a ∧ y ∈ J b ∧ a ≠ b := ⟨i, j, hxi, hyj, hij⟩
      have hb : ∃ a b : Fin 3, y ∈ J a ∧ z ∈ J b ∧ a ≠ b := ⟨j, k, hyj, hzk, hjk⟩
      have hc : ∃ a b : Fin 3, z ∈ J a ∧ x ∈ J b ∧ a ≠ b := ⟨k, i, hzk, hxi, hki⟩
      simp only [ha, hb, hc, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (i, j, k)]
      · simp [Set.mem_prod, hxi, hyj, hzk]
      · intro t _ hne
        simp only [Set.indicator_apply, Set.mem_prod]
        split_ifs with hmem
        · exfalso
          have h1' : t.1 = i := by
            by_contra hc'; exact Set.disjoint_left.mp (hJdisj t.1 i hc') hmem.1 hxi
          have h2' : t.2.1 = j := by
            by_contra hc'; exact Set.disjoint_left.mp (hJdisj t.2.1 j hc') hmem.2.1 hyj
          have h3' : t.2.2 = k := by
            by_contra hc'; exact Set.disjoint_left.mp (hJdisj t.2.2 k hc') hmem.2.2 hzk
          exact hne (by rcases t with ⟨a, b, c⟩; simp_all)
        · rfl
      · intro hnot
        exfalso
        apply hnot
        simp [S, hij, hjk, hki]
    · have hlhs : (if ∃ a b : Fin 3, x ∈ J a ∧ y ∈ J b ∧ a ≠ b then (1 : ℝ) else 0) *
          (if ∃ a b : Fin 3, y ∈ J a ∧ z ∈ J b ∧ a ≠ b then (1 : ℝ) else 0) *
          (if ∃ a b : Fin 3, z ∈ J a ∧ x ∈ J b ∧ a ≠ b then (1 : ℝ) else 0) = 0 := by
        split_ifs with ha hb hc
        · exfalso
          rcases ha with ⟨i, j, hxi, hyj, hij⟩
          rcases hb with ⟨j', k, hyj', hzk, hjk⟩
          rcases hc with ⟨k', i', hzk', hxi', hki⟩
          have hj : j' = j := by
            by_contra hc'; exact Set.disjoint_left.mp (hJdisj j' j hc') hyj' hyj
          have hk : k' = k := by
            by_contra hc'; exact Set.disjoint_left.mp (hJdisj k' k hc') hzk' hzk
          have hi : i' = i := by
            by_contra hc'; exact Set.disjoint_left.mp (hJdisj i' i hc') hxi' hxi
          rw [hj] at hjk
          rw [hk, hi] at hki
          exact h1 ⟨i, j, k, hxi, hyj, hzk, hij, hjk, hki⟩
        all_goals simp
      rw [hlhs]
      symm
      apply Finset.sum_eq_zero
      intro t ht
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [Set.indicator_apply, Set.mem_prod]
      split_ifs with hmem
      · exfalso; exact h1 ⟨t.1, t.2.1, t.2.2, hmem.1, hmem.2.1, hmem.2.2, ht.1, ht.2.1, ht.2.2⟩
      · rfl
  dsimp [triangleDensity]
  rw [hfun, integral_sum_aux S (fun t q => (J t.1 ×ˢ (J t.2.1 ×ˢ J t.2.2)).indicator (fun _ => (1 : ℝ)) q)
    (fun t _ => (integrable_const (1 : ℝ)).indicator ((hJm t.1).prod ((hJm t.2.1).prod (hJm t.2.2))))]
  have hterm : ∀ t ∈ S,
      ∫ q, (J t.1 ×ˢ (J t.2.1 ×ˢ J t.2.2)).indicator (fun _ => (1 : ℝ)) q ∂μ01cube = 1 / 27 := by
    intro t _
    have hmeas : MeasurableSet (J t.1 ×ˢ (J t.2.1 ×ˢ J t.2.2)) :=
      (hJm t.1).prod ((hJm t.2.1).prod (hJm t.2.2))
    rw [integral_indicator_const (1 : ℝ) hmeas]
    simp only [Measure.real, smul_eq_mul, mul_one, μ01cube, Measure.prod_prod, hJvol, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hScard]
  norm_num

theorem refute_claim_3 : ¬ claim_3 := by
  intro ⟨_, hthm⟩
  set p : ℝ := 1 / 2
  set t : ℝ := 1 / 36
  have hp0 : 0 < p := by norm_num
  have hp1 : p < 1 := by norm_num
  have hpt : p ^ 3 / 6 < t := by norm_num [p, t]
  have ht16 : t < 1 / 6 := by norm_num [t]
  rcases hthm p hp0 hp1 t hpt ht16 with ⟨hFstar_ne, _, hbound⟩
  rcases hbound (1 / 54) (by norm_num) with ⟨C, hCpos, hC⟩
  have hFstarT := ((prove_claim_4 p hp0 hp1).2.2 t hpt ht16).2.2
  have htop_dist : (1 / 54 : ℝ) ≤
      Metric.infDist (toQuot (graphToGraphon (⊤ : SimpleGraph (Fin 3)))) (FstarQuot p t) := by
    rw [Metric.le_infDist hFstar_ne]
    intro w hw
    have hTw := hFstarT w hw
    have hd := abs_triangleDensityQuot_sub_le_dist (toQuot (graphToGraphon (⊤ : SimpleGraph (Fin 3)))) w
    rw [triangleDensityQuot_mk, graphToGraphon_triangleDensity_fin3_top, hTw] at hd
    have : |(1 / 27 : ℝ) - t| = 1 / 108 := by norm_num [t]
    linarith
  have htri_iff : ∀ G : SimpleGraph (Fin 3),
      t * (3 : ℝ) ^ 3 ≤ (triangleCount G : ℝ) ↔ G = ⊤ := by
    intro G
    have hval : t * (3 : ℝ) ^ 3 = 3 / 4 := by norm_num [t]
    rw [hval]
    constructor
    · intro hge
      have hpos : 0 < triangleCount G := by
        by_contra h0
        push_neg at h0
        have heq : triangleCount G = 0 := Nat.eq_zero_of_le_zero h0
        rw [heq] at hge
        norm_num at hge
      unfold triangleCount at hpos
      rcases Finset.card_pos.mp hpos with ⟨⟨i, j, k⟩, hmem⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨hij, hjk, h1, h2, h3⟩
      have hi0 : i = 0 := Fin.ext (by
        have := i.isLt; have := j.isLt; have := k.isLt
        change i.val < j.val at hij; change j.val < k.val at hjk; omega)
      have hj1 : j = 1 := Fin.ext (by
        have := i.isLt; have := j.isLt; have := k.isLt
        change i.val < j.val at hij; change j.val < k.val at hjk; omega)
      have hk2 : k = 2 := Fin.ext (by
        have := i.isLt; have := j.isLt; have := k.isLt
        change i.val < j.val at hij; change j.val < k.val at hjk; omega)
      subst hi0; subst hj1; subst hk2
      ext a b
      fin_cases a <;> fin_cases b <;> simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]
    · rintro rfl
      have hcard : triangleCount (⊤ : SimpleGraph (Fin 3)) = 1 := by
        unfold triangleCount
        have hcard_eq : ∀ (d : DecidablePred (fun t : Fin 3 × Fin 3 × Fin 3 =>
            t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ (⊤ : SimpleGraph (Fin 3)).Adj t.1 t.2.1 ∧
            (⊤ : SimpleGraph (Fin 3)).Adj t.2.1 t.2.2 ∧ (⊤ : SimpleGraph (Fin 3)).Adj t.2.2 t.1)),
            (@Finset.filter _ _ d Finset.univ).card = 1 := by
          intro d
          have hsub : @Finset.filter _ _ d Finset.univ = {(0, 1, 2)} := by
            ext ⟨a, b, c⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Prod.mk.injEq, SimpleGraph.top_adj]
            fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
          rw [hsub]; rfl
        exact hcard_eq _
      rw [hcard]; norm_num
  have hevent_eq : {G : SimpleGraph (Fin 3) | t * (3 : ℝ) ^ 3 ≤ (triangleCount G : ℝ)} = {⊤} := by
    ext G; simp [htri_iff]
  have hnum_eq : {G : SimpleGraph (Fin 3) | (1 / 54 : ℝ) ≤
      Metric.infDist (toQuot (graphToGraphon G)) (FstarQuot p t) ∧
      t * (3 : ℝ) ^ 3 ≤ (triangleCount G : ℝ)} = {⊤} := by
    ext G
    constructor
    · rintro ⟨_, h2⟩; exact (htri_iff G).mp h2
    · rintro rfl; exact ⟨htop_dist, (htri_iff ⊤).mpr rfl⟩
  have hprob_pos : 0 < erProb 3 p {G | t * (3 : ℝ) ^ 3 ≤ (triangleCount G : ℝ)} := by
    rw [hevent_eq]
    unfold erProb
    rw [Finset.sum_eq_single (⊤ : SimpleGraph (Fin 3))]
    · simp only [Set.mem_singleton_iff, ↓reduceIte]
      dsimp [erWeight]
      positivity [sub_pos.mpr hp1]
    · intro G _ hG; simp [hG]
    · intro hnot; simp at hnot
  have hinst := hC 3 (by norm_num) (by simpa using hprob_pos)
  simp only [Nat.cast_ofNat] at hinst
  have htop_pos : 0 < erProb 3 p {⊤} := by rwa [← hevent_eq]
  rw [hnum_eq, hevent_eq, div_self htop_pos.ne'] at hinst
  have hexp_lt : Real.exp (-C * (3 : ℝ) ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  linarith

/-- Theorem 4.5 (Double phase transition). -/
def claim_5 : Prop :=
  ∃ p0 : ℝ, 0 < p0 ∧
    ∀ p : ℝ, 0 < p → p < 1 → p ≤ p0 →
      ∃ t' t'' : ℝ, p ^ 3 / 6 < t' ∧ t' < t'' ∧ t'' < 1 / 6 ∧
        (∀ t : ℝ, (t ∈ Set.Ioo (p ^ 3 / 6) t' ∨ t ∈ Set.Ioo t'' (1 / 6)) →
          ∃ (ht0 : 0 ≤ (6 * t) ^ ((1 : ℝ) / 3)) (ht1 : (6 * t) ^ ((1 : ℝ) / 3) ≤ 1),
            constGraphon ((6 * t) ^ ((1 : ℝ) / 3)) ht0 ht1 ∈ Fstar p t) ∧
        (∃ S : Set ℝ, S.Nonempty ∧ S ⊆ Set.Ioo t' t'' ∧
          ∀ t ∈ S, ∀ f ∈ Fstar p t, ¬ ∃ c : ℝ, ∀ᵐ z ∂μ01sq, f.toFun z = c)


/-- Clique graphon chi_r = 1_{[0,r]^2} for r in [0,1]. -/
noncomputable def cliqueGraphon (r : ℝ) : Graphon where
  toFun := fun p => if (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r then 1 else 0
  measurable := by
    have hset : {p : UnitI × UnitI | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r} =
        {x : UnitI | (x : ℝ) ≤ r} ×ˢ {y : UnitI | (y : ℝ) ≤ r} := rfl
    have hm : MeasurableSet {p : UnitI × UnitI | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r} := by
      rw [hset]
      exact (measurableSet_Iic.preimage measurable_subtype_coe).prod
        (measurableSet_Iic.preimage measurable_subtype_coe)
    exact Measurable.ite hm measurable_const measurable_const
  symm := fun x y => by simp [and_comm]
  nonneg := fun p => by split_ifs <;> norm_num
  le_one := fun p => by split_ifs <;> norm_num

lemma triangleDensity_cliqueGraphon {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    triangleDensity (cliqueGraphon r) = r ^ 3 / 6 := by
  let A : Set UnitI := {x : UnitI | (x : ℝ) ≤ r}
  have hAm : MeasurableSet A := measurableSet_Iic.preimage measurable_subtype_coe
  have hfun : (fun q : UnitI × UnitI × UnitI =>
      (cliqueGraphon r).toFun (q.1, q.2.1) *
      (cliqueGraphon r).toFun (q.2.1, q.2.2) *
      (cliqueGraphon r).toFun (q.2.2, q.1)) =
      (A ×ˢ (A ×ˢ A)).indicator (fun _ => (1 : ℝ)) := by
    ext ⟨x, y, z⟩
    simp only [cliqueGraphon, Set.indicator_apply, Set.mem_prod, A, Set.mem_setOf_eq]
    by_cases hx : (x : ℝ) ≤ r <;> by_cases hy : (y : ℝ) ≤ r <;> by_cases hz : (z : ℝ) ≤ r <;>
      simp [hx, hy, hz]
  dsimp [triangleDensity]
  rw [hfun, integral_indicator_const (1 : ℝ) (hAm.prod (hAm.prod hAm))]
  simp only [Measure.real, smul_eq_mul, mul_one, μ01cube, Measure.prod_prod, ENNReal.toReal_mul,
    A, μ01_le_real hr0 hr1]
  ring

lemma IpGraphon_cliqueGraphon {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IpGraphon p (cliqueGraphon r) = r ^ 2 * ipScalar p 1 + (1 - r ^ 2) * ipScalar p 0 := by
  let A : Set UnitI := {x : UnitI | (x : ℝ) ≤ r}
  have hAm : MeasurableSet A := measurableSet_Iic.preimage measurable_subtype_coe
  have hfun : (fun z : UnitI × UnitI => ipScalar p ((cliqueGraphon r).toFun z)) =
      fun z => (A ×ˢ A).indicator (fun _ => ipScalar p 1 - ipScalar p 0) z + ipScalar p 0 := by
    ext ⟨x, y⟩
    simp only [cliqueGraphon, Set.indicator_apply, Set.mem_prod, A, Set.mem_setOf_eq]
    by_cases h : (x : ℝ) ≤ r ∧ (y : ℝ) ≤ r <;> simp [h]
  dsimp [IpGraphon]
  rw [hfun, integral_add ((integrable_const _).indicator (hAm.prod hAm)) (integrable_const _),
      integral_indicator_const _ (hAm.prod hAm), integral_const]
  simp only [Measure.real, μ01sq, Measure.prod_prod, ENNReal.toReal_mul, A, μ01_le_real hr0 hr1,
    measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  ring

lemma triangleDensity_le_cube_integral (f : Graphon) :
    triangleDensity f ≤ (1 / 6 : ℝ) * ∫ z, (f.toFun z) ^ 3 ∂μ01sq := by
  dsimp [triangleDensity]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hint_sq : Integrable (fun z : UnitI × UnitI => (f.toFun z) ^ 3) μ01sq := by
    refine Integrable.of_bound (f.measurable.pow_const 3).aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (f.nonneg z) 3)]
    exact pow_le_one₀ (f.nonneg z) (f.le_one z)
  have hint1 : Integrable (fun q : UnitI × UnitI × UnitI => (f.toFun (q.1, q.2.1)) ^ 3) μ01cube := by
    have hm := (f.measurable.comp meas_p12).pow_const 3
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (f.nonneg _) 3)]
    exact pow_le_one₀ (f.nonneg _) (f.le_one _)
  have hint2 : Integrable (fun q : UnitI × UnitI × UnitI => (f.toFun (q.2.1, q.2.2)) ^ 3) μ01cube := by
    have hm := (f.measurable.comp meas_p23).pow_const 3
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (f.nonneg _) 3)]
    exact pow_le_one₀ (f.nonneg _) (f.le_one _)
  have hint3 : Integrable (fun q : UnitI × UnitI × UnitI => (f.toFun (q.2.2, q.1)) ^ 3) μ01cube := by
    have hm := (f.measurable.comp meas_p31).pow_const 3
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (f.nonneg _) 3)]
    exact pow_le_one₀ (f.nonneg _) (f.le_one _)
  have hamgm : ∀ q : UnitI × UnitI × UnitI,
      f.toFun (q.1, q.2.1) * f.toFun (q.2.1, q.2.2) * f.toFun (q.2.2, q.1) ≤
      (1 / 3 : ℝ) * ((f.toFun (q.1, q.2.1)) ^ 3 + (f.toFun (q.2.1, q.2.2)) ^ 3 +
        (f.toFun (q.2.2, q.1)) ^ 3) := by
    intro q
    set a := f.toFun (q.1, q.2.1)
    set b := f.toFun (q.2.1, q.2.2)
    set c := f.toFun (q.2.2, q.1)
    have ha : 0 ≤ a := f.nonneg _
    have hb : 0 ≤ b := f.nonneg _
    have hc : 0 ≤ c := f.nonneg _
    have hfact : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
        (1 / 2 : ℝ) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
      positivity
    linarith
  have h1 : ∫ q, (f.toFun (q.2.1, q.2.2)) ^ 3 ∂μ01cube = ∫ z, (f.toFun z) ^ 3 ∂μ01sq := by
    dsimp [μ01cube]
    rw [integral_prod _ hint2]
    simp [μ01sq]
  have h2 : ∫ q, (f.toFun (q.1, q.2.1)) ^ 3 ∂μ01cube = ∫ z, (f.toFun z) ^ 3 ∂μ01sq := by
    have hc := cycCube_mp.integral_comp cycCube.measurableEmbedding
      (fun q : UnitI × UnitI × UnitI => (f.toFun (q.2.1, q.2.2)) ^ 3)
    simpa [cycCube_apply, h1] using hc
  have h3 : ∫ q, (f.toFun (q.2.2, q.1)) ^ 3 ∂μ01cube = ∫ z, (f.toFun z) ^ 3 ∂μ01sq := by
    have hc := cycCube_symm_mp.integral_comp cycCube.symm.measurableEmbedding
      (fun q : UnitI × UnitI × UnitI => (f.toFun (q.2.1, q.2.2)) ^ 3)
    simpa [cycCube_symm_apply, h1] using hc
  calc ∫ q, f.toFun (q.1, q.2.1) * f.toFun (q.2.1, q.2.2) * f.toFun (q.2.2, q.1) ∂μ01cube
      ≤ ∫ q, (1 / 3 : ℝ) * ((f.toFun (q.1, q.2.1)) ^ 3 + (f.toFun (q.2.1, q.2.2)) ^ 3 +
          (f.toFun (q.2.2, q.1)) ^ 3) ∂μ01cube :=
        integral_mono (triangleDensity_integrable f) (((hint1.add hint2).add hint3).const_mul _) hamgm
    _ = (1 / 3 : ℝ) * ((∫ q, (f.toFun (q.1, q.2.1)) ^ 3 ∂μ01cube) +
          (∫ q, (f.toFun (q.2.1, q.2.2)) ^ 3 ∂μ01cube) +
          (∫ q, (f.toFun (q.2.2, q.1)) ^ 3 ∂μ01cube)) := by
        have hint12 : Integrable (fun q : UnitI × UnitI × UnitI =>
            (f.toFun (q.1, q.2.1)) ^ 3 + (f.toFun (q.2.1, q.2.2)) ^ 3) μ01cube := hint1.add hint2
        rw [integral_const_mul, integral_add hint12 hint3, integral_add hint1 hint2]
    _ = ∫ z, (f.toFun z) ^ 3 ∂μ01sq := by rw [h1, h2, h3]; ring

lemma constGraphon_mem_Fstar_of_support {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ht0 : 0 < t) (ht16 : t < 1 / 6)
    (hu0 : 0 ≤ (6 * t) ^ ((1 : ℝ) / 3)) (hu1 : (6 * t) ^ ((1 : ℝ) / 3) ≤ 1)
    (hsup : ∃ β : ℝ, 0 < β ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1,
      β * (u ^ 3 / 6) - ipScalar p u ≤ β * t - ipScalar p ((6 * t) ^ ((1 : ℝ) / 3))) :
    constGraphon ((6 * t) ^ ((1 : ℝ) / 3)) hu0 hu1 ∈ Fstar p t := by
  rcases hsup with ⟨β, hβpos, hβ⟩
  have hTconst : triangleDensity (constGraphon ((6 * t) ^ ((1 : ℝ) / 3)) hu0 hu1) = t := by
    rw [triangleDensity_const]
    have h3 : ((6 * t) ^ ((1 : ℝ) / 3)) ^ 3 = 6 * t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h3]; ring
  refine ⟨hTconst.ge, ?_⟩
  apply le_antisymm
  · rw [IpGraphon_const]
    apply le_csInf (phi_set_nonempty ht16.le)
    rintro _ ⟨f, hfT, rfl⟩
    have hcube := triangleDensity_le_cube_integral f
    have hint_cube : Integrable (fun z : UnitI × UnitI => (f.toFun z) ^ 3) μ01sq := by
      refine Integrable.of_bound (f.measurable.pow_const 3).aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (f.nonneg z) 3)]
      exact pow_le_one₀ (f.nonneg z) (f.le_one z)
    have hint_diff : Integrable (fun z => β * ((f.toFun z) ^ 3 / 6) - ipScalar p (f.toFun z)) μ01sq :=
      ((hint_cube.div_const 6).const_mul β).sub (IpGraphon_integrable hp0 hp1 f)
    have hmono := integral_mono hint_diff (integrable_const _) (fun z => hβ (f.toFun z) ⟨f.nonneg z, f.le_one z⟩)
    rw [integral_sub ((hint_cube.div_const 6).const_mul β) (IpGraphon_integrable hp0 hp1 f),
        integral_const_mul, integral_div, integral_const] at hmono
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hmono
    have h1 : β * t ≤ β * triangleDensity f := mul_le_mul_of_nonneg_left hfT hβpos.le
    have h2 : β * triangleDensity f ≤ β * ((∫ z, (f.toFun z) ^ 3 ∂μ01sq) / 6) := by
      have : triangleDensity f ≤ (∫ z, (f.toFun z) ^ 3 ∂μ01sq) / 6 := by linarith
      exact mul_le_mul_of_nonneg_left this hβpos.le
    dsimp [IpGraphon] at hmono ⊢
    linarith
  · exact phi_le_Ip hp0 hp1 hTconst.ge

lemma hasDerivAt_slopeRatio {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun x : ℝ => (1 / x ^ 2) * Real.log (x * (1 - p) / (p * (1 - x))))
      ((1 / u ^ 3) * (1 / (1 - u) - 2 * Real.log (u * (1 - p) / (p * (1 - u))))) u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hdlog : HasDerivAt (fun x : ℝ => Real.log (x * (1 - p) / (p * (1 - x))))
      (1 / (u * (1 - u))) u := by
    have hev : (fun x : ℝ => Real.log (x * (1 - p) / (p * (1 - x)))) =ᶠ[nhds u]
        (fun x : ℝ => Real.log x + Real.log (1 - p) - Real.log p - Real.log (1 - x)) := by
      filter_upwards [Ioo_mem_nhds hu0 hu1] with x hx
      rw [Real.log_div (mul_pos hx.1 h1p).ne' (mul_pos hp0 (sub_pos.mpr hx.2)).ne',
          Real.log_mul hx.1.ne' h1p.ne', Real.log_mul hp0.ne' (sub_pos.mpr hx.2).ne']
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 := Real.hasDerivAt_log hu0.ne'
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - u)⁻¹) u := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        refine ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv ?_; ring
      refine ((Real.hasDerivAt_log h1u.ne').comp u hsub).congr_deriv ?_; ring
    have htot := ((h1.add_const (Real.log (1 - p))).sub_const (Real.log p)).sub h2
    refine htot.congr_deriv ?_
    field_simp [hu0.ne', h1u.ne']
    ring
  have hdinv : HasDerivAt (fun x : ℝ => 1 / x ^ 2) (-2 / u ^ 3) u := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      refine ((hasDerivAt_id' u).pow 2).congr_deriv ?_; ring
    have hinv := (hasDerivAt_const u (1 : ℝ)).div hsq (pow_pos hu0 2).ne'
    refine hinv.congr_deriv ?_
    field_simp [hu0.ne']
    ring
  have hprod := hdinv.mul hdlog
  refine hprod.congr_deriv ?_
  field_simp [hu0.ne', h1u.ne']
  ring

set_option maxHeartbeats 800000 in
theorem prove_claim_5 : claim_5 := by
  refine ⟨(1 : ℝ) / (2 : ℝ) ^ 22, by positivity, fun p hp0 hp1 hple => ?_⟩
  have hp_half : p < 1 / 2 := hple.trans_lt (by norm_num)
  set r0 : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 3)
  have hr0_cube : r0 ^ 3 = 1 / 2 := by
    dsimp [r0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hr0_gt : (3 / 4 : ℝ) < r0 := by
    by_contra hle; push_neg at hle
    have : r0 ^ 3 ≤ (3 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 3
    rw [hr0_cube] at this; norm_num at this
  have hr0_lt : r0 < 4 / 5 := by
    by_contra hge; push_neg at hge
    have : (4 / 5 : ℝ) ^ 3 ≤ r0 ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    rw [hr0_cube] at this; norm_num at this
  have hp_lt_r0 : p < r0 := hp_half.trans (by linarith)
  -- Helper ratio phi_p(u) = (1/u^2) log(u(1-p)/(p(1-u)))
  let slopeR : ℝ → ℝ := fun u => (1 / u ^ 2) * Real.log (u * (1 - p) / (p * (1 - u)))
  have hslopeR_cont : ContinuousOn slopeR (Set.Ioo 0 1) := by
    intro u hu
    have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
    have hu0 : u ≠ 0 := hu.1.ne'
    have harg : u * (1 - p) / (p * (1 - u)) ≠ 0 :=
      (div_pos (mul_pos hu.1 (sub_pos.mpr hp1)) (mul_pos hp0 (sub_pos.mpr hu.2))).ne'
    have h1 : ContinuousAt (fun x : ℝ => 1 / x ^ 2) u := by fun_prop (disch := positivity)
    have h2 : ContinuousAt (fun x : ℝ => x * (1 - p) / (p * (1 - x))) u := by
      have hp1u : p * (1 - u) ≠ 0 := mul_ne_zero hp0.ne' h1u
      fun_prop (disch := assumption)
    exact (h1.mul (h2.log harg)).continuousWithinAt
  have hslopeR_p : slopeR p = 0 := by
    simp [slopeR, div_self (mul_pos hp0 (sub_pos.mpr hp1)).ne']
  -- Step 1: Find u1 in (p, r0) where slopeR is monotone on [p, u1]
  have hu1_ex : ∃ u1 : ℝ, p < u1 ∧ u1 < r0 ∧
      ∀ u ∈ Set.Icc p u1, 2 * Real.log (u * (1 - p) / (p * (1 - u))) ≤ 1 := by
    have hcont : ContinuousAt (fun u : ℝ => 2 * Real.log (u * (1 - p) / (p * (1 - u)))) p := by
      have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
      have hp1p : p * (1 - p) ≠ 0 := mul_ne_zero hp0.ne' h1p
      have harg : p * (1 - p) / (p * (1 - p)) ≠ 0 := by rw [div_self hp1p]; norm_num
      have h2 : ContinuousAt (fun x : ℝ => x * (1 - p) / (p * (1 - x))) p := by
        fun_prop (disch := assumption)
      exact continuousAt_const.mul (h2.log harg)
    have hval0 : (2 : ℝ) * Real.log (p * (1 - p) / (p * (1 - p))) = 0 := by
      rw [div_self (mul_pos hp0 (sub_pos.mpr hp1)).ne', Real.log_one, mul_zero]
    rcases Metric.continuousAt_iff.mp hcont 1 zero_lt_one with ⟨δ, hδ, hδstep⟩
    set u1 := min (p + δ / 2) ((p + r0) / 2)
    refine ⟨u1, lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith), ?_⟩
    intro u hu
    have hdist : dist u p < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      have : u1 ≤ p + δ / 2 := min_le_left _ _
      linarith [hu.2]
    have hres := hδstep hdist
    rw [Real.dist_eq, hval0, sub_zero] at hres
    linarith [(abs_lt.mp hres).2]
  rcases hu1_ex with ⟨u1, hpu1, hu1r0, hu1log⟩
  have hslopeR_mono1 : MonotoneOn slopeR (Set.Icc p u1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc p u1)
    · exact hslopeR_cont.mono (fun u hu => ⟨hp0.trans_le hu.1, hu.2.trans_lt (hu1r0.trans (hr0_lt.trans (by norm_num)))⟩)
    · intro u hu
      rw [interior_Icc] at hu
      exact (hasDerivAt_slopeRatio hp0 hp1 (hp0.trans hu.1) (hu.2.trans (hu1r0.trans (hr0_lt.trans (by norm_num))))).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : 0 < u := hp0.trans hu.1
      have hu1' : u < 1 := hu.2.trans (hu1r0.trans (hr0_lt.trans (by norm_num)))
      rw [(hasDerivAt_slopeRatio hp0 hp1 hu0 hu1').deriv]
      apply mul_nonneg (by positivity)
      have h1 : 1 ≤ 1 / (1 - u) := by
        rw [le_div_iff₀ (sub_pos.mpr hu1')]; linarith
      have h2 := hu1log u ⟨hu.1.le, hu.2.le⟩
      linarith
  -- Step 2: Find u' in (p, u1) so that for all u0 in (p, u'), ipScalar p u0 + slopeR u0 / 6 <= ipScalar p u1
  have hu'_ex : ∃ u' : ℝ, p < u' ∧ u' < u1 ∧
      ∀ u0 ∈ Set.Ioo p u', ipScalar p u0 + slopeR u0 / 6 ≤ ipScalar p u1 := by
    have hip1_pos : 0 < ipScalar p u1 := by
      have hsq := ipScalar_ge_sq hp0 hp1 (hp0.le.trans hpu1.le) (hu1r0.le.trans (hr0_lt.le.trans (by norm_num)))
      have : 0 < (u1 - p) ^ 2 := by positivity [sub_pos.mpr hpu1]
      linarith
    have hcont : ContinuousAt (fun u : ℝ => ipScalar p u + slopeR u / 6) p := by
      have hc1 : ContinuousAt (ipScalar p) p := (hasDerivAt_ipScalar hp0 hp1 hp0 hp1).continuousAt
      have hc2 : ContinuousAt slopeR p := (hslopeR_cont p ⟨hp0, hp1⟩).continuousAt (Ioo_mem_nhds hp0 hp1)
      exact hc1.add (hc2.div_const 6)
    have hval0 : ipScalar p p + slopeR p / 6 = 0 := by rw [ipScalar_self hp0 hp1, hslopeR_p]; ring
    rcases Metric.continuousAt_iff.mp hcont (ipScalar p u1) hip1_pos with ⟨δ, hδ, hδstep⟩
    set u' := min (p + δ / 2) ((p + u1) / 2)
    refine ⟨u', lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith), ?_⟩
    intro u0 hu0
    have hdist : dist u0 p < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu0.1.le)]
      have : u' ≤ p + δ / 2 := min_le_left _ _
      linarith [hu0.2]
    have hres := hδstep hdist
    rw [Real.dist_eq, hval0, sub_zero] at hres
    linarith [(abs_lt.mp hres).2]
  rcases hu'_ex with ⟨u', hpu', hu'u1, hu'bound⟩
  -- Step 3: Find u2 in (r0, 1) where slopeR is monotone on [u2, 1)
  have hu2_ex : ∃ u2 : ℝ, r0 < u2 ∧ u2 < 1 ∧
      ∀ u ∈ Set.Ico u2 1, 2 * Real.log (u * (1 - p) / (p * (1 - u))) ≤ 1 / (1 - u) := by
    -- Note for u in [u2, 1): 2 log(u(1-p)/(p(1-u))) <= 2 log(1/p) + 2 log(1/(1-u)) <= 2 log(1/p) + 4 / sqrt(1-u)
    set M : ℝ := max (2 * Real.log (1 / p)) 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    -- Choose u2 close enough to 1 so that 1 - u2 <= 1 / (4 * (M + 4))^2
    set gap := min ((1 - r0) / 2) (1 / (4 * (M + 4)) ^ 2)
    have hgap_pos : 0 < gap := lt_min (by linarith) (by positivity)
    set u2 := 1 - gap
    have hr0u2 : r0 < u2 := by
      have : gap ≤ (1 - r0) / 2 := min_le_left _ _
      linarith
    have hu2lt1 : u2 < 1 := by linarith
    refine ⟨u2, hr0u2, hu2lt1, fun u hu => ?_⟩
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    have h1u_le : 1 - u ≤ 1 / (4 * (M + 4)) ^ 2 := by
      have h1 : 1 - u ≤ gap := by linarith [hu.1]
      exact h1.trans (min_le_right _ _)
    have hsqrt_le : Real.sqrt (1 - u) ≤ 1 / (4 * (M + 4)) := by
      have h1 := Real.sqrt_le_sqrt h1u_le
      rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)] at h1
    have hinv_sqrt : 4 * (M + 4) ≤ 1 / Real.sqrt (1 - u) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr h1u_pos)]
      have h2 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : (0 : ℝ) ≤ 4 * (M + 4))
      have h3 : 4 * (M + 4) * (1 / (4 * (M + 4))) = 1 := by field_simp [(by positivity : (0 : ℝ) < 4 * (M + 4)).ne']
      linarith
    have hlog_bound : Real.log (1 / (1 - u)) ≤ 2 * (1 / Real.sqrt (1 - u)) := by
      have hsq : 1 / (1 - u) = (1 / Real.sqrt (1 - u)) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt h1u_pos.le]
      rw [hsq, Real.log_pow]
      have hle := Real.log_le_sub_one_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr h1u_pos))
      push_cast
      linarith
    have hu_pos : 0 < u := (by linarith : (0 : ℝ) < r0).trans (hr0u2.trans_le hu.1)
    have harg_le : u * (1 - p) / (p * (1 - u)) ≤ (1 / p) * (1 / (1 - u)) := by
      have h1 : u * (1 - p) ≤ 1 := by nlinarith [hu.2, hp0]
      have : u * (1 - p) / (p * (1 - u)) ≤ 1 / (p * (1 - u)) :=
        div_le_div_of_nonneg_right h1 (mul_pos hp0 h1u_pos).le
      rwa [one_div_mul_one_div]
    have hlog_le : Real.log (u * (1 - p) / (p * (1 - u))) ≤ Real.log (1 / p) + Real.log (1 / (1 - u)) := by
      have h1 := Real.log_le_log (div_pos (mul_pos hu_pos (sub_pos.mpr hp1)) (mul_pos hp0 h1u_pos)) harg_le
      rwa [Real.log_mul (div_pos zero_lt_one hp0).ne' (div_pos zero_lt_one h1u_pos).ne'] at h1
    have hM1 : 2 * Real.log (1 / p) ≤ M := le_max_left _ _
    have hinv_ge : (1 / Real.sqrt (1 - u)) * (1 / Real.sqrt (1 - u)) = 1 / (1 - u) := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt h1u_pos.le]
    have hinv_ge2 : (M + 4) * (1 / Real.sqrt (1 - u)) ≤ 1 / (1 - u) := by
      rw [← hinv_ge]
      have : M + 4 ≤ 1 / Real.sqrt (1 - u) := by linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hinv_ge1 : 1 ≤ 1 / Real.sqrt (1 - u) := by linarith
    nlinarith
  rcases hu2_ex with ⟨u2, hr0u2, hu2lt1, hu2log⟩
  have hslopeR_mono2 : MonotoneOn slopeR (Set.Ico u2 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico u2 1)
    · exact hslopeR_cont.mono (fun u hu => ⟨(by linarith : (0 : ℝ) < r0).trans (hr0u2.trans_le hu.1), hu.2⟩)
    · intro u hu
      rw [interior_Ico] at hu
      exact (hasDerivAt_slopeRatio hp0 hp1 ((by linarith : (0 : ℝ) < r0).trans (hr0u2.trans hu.1)) hu.2).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      have hu0 : 0 < u := (by linarith : (0 : ℝ) < r0).trans (hr0u2.trans hu.1)
      rw [(hasDerivAt_slopeRatio hp0 hp1 hu0 hu.2).deriv]
      apply mul_nonneg (by positivity)
      linarith [hu2log u ⟨hu.1.le, hu.2⟩]
  -- Step 4: Find u'' in (u2, 1) so that for all u0 in (u'', 1), slopeR u0 * (u0^3 - u2^3) / 6 >= ipScalar p 1
  have hu''_ex : ∃ u'' : ℝ, u2 < u'' ∧ u'' < 1 ∧
      ∀ u0 ∈ Set.Ioo u'' 1, ipScalar p 1 ≤ slopeR u0 * (u0 ^ 3 - u2 ^ 3) / 6 := by
    set mid := (u2 + 1) / 2
    have hu2mid : u2 < mid := by dsimp [mid]; linarith
    have hmid1 : mid < 1 := by dsimp [mid]; linarith
    have hdiff_pos : 0 < mid ^ 3 - u2 ^ 3 := by
      have hu2pos : 0 < u2 := (by linarith : (0 : ℝ) < r0).trans hr0u2
      have : u2 ^ 3 < mid ^ 3 := pow_lt_pow_left₀ hu2mid hu2pos.le (by norm_num)
      linarith
    set K : ℝ := 6 * ipScalar p 1 / (mid ^ 3 - u2 ^ 3) + 1
    have hKpos : 0 < K := by
      have := ipScalar_nonneg hp0 hp1 zero_le_one le_rfl
      positivity
    -- Need log(u0(1-p)/(p(1-u0))) >= K, i.e., 1 - u0 <= mid * (1 - p) / (p * exp K)
    set gap := min ((1 - mid) / 2) (mid * (1 - p) / (p * Real.exp K))
    have hmid_pos : 0 < mid := (by linarith : (0 : ℝ) < r0).trans (hr0u2.trans hu2mid)
    have hgap_pos : 0 < gap := lt_min (by linarith) (div_pos (mul_pos hmid_pos (sub_pos.mpr hp1)) (mul_pos hp0 (Real.exp_pos K)))
    set u'' := 1 - gap
    have hmid_lt : mid < u'' := by
      have : gap ≤ (1 - mid) / 2 := min_le_left _ _
      linarith
    refine ⟨u'', hu2mid.trans hmid_lt, by linarith, fun u0 hu0 => ?_⟩
    have h1u0_pos : 0 < 1 - u0 := sub_pos.mpr hu0.2
    have h1u0_le : 1 - u0 ≤ mid * (1 - p) / (p * Real.exp K) :=
      (by linarith [hu0.1] : 1 - u0 ≤ gap).trans (min_le_right _ _)
    have hexp_le : Real.exp K ≤ u0 * (1 - p) / (p * (1 - u0)) := by
      rw [le_div_iff₀ (mul_pos hp0 h1u0_pos)]
      have h1 : p * Real.exp K * (1 - u0) ≤ mid * (1 - p) := by
        have := mul_le_mul_of_nonneg_left h1u0_le (mul_pos hp0 (Real.exp_pos K)).le
        rwa [mul_div_cancel₀ _ (mul_pos hp0 (Real.exp_pos K)).ne'] at this
      have h2 : mid * (1 - p) ≤ u0 * (1 - p) :=
        mul_le_mul_of_nonneg_right (hmid_lt.le.trans hu0.1.le) (sub_pos.mpr hp1).le
      linarith
    have hlog_ge : K ≤ Real.log (u0 * (1 - p) / (p * (1 - u0))) := by
      rw [← Real.log_exp K]
      exact Real.log_le_log (Real.exp_pos K) hexp_le
    have hslope_ge : K ≤ slopeR u0 := by
      dsimp [slopeR]
      have hu0_pos : 0 < u0 := hmid_pos.trans (hmid_lt.trans hu0.1)
      have hinv1 : 1 ≤ 1 / u0 ^ 2 := by
        rw [le_div_iff₀ (pow_pos hu0_pos 2)]
        have : u0 ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hu0_pos.le hu0.2.le 2
        linarith
      nlinarith
    have hcube_ge : mid ^ 3 - u2 ^ 3 ≤ u0 ^ 3 - u2 ^ 3 := by
      have : mid ^ 3 ≤ u0 ^ 3 := pow_le_pow_left₀ hmid_pos.le (hmid_lt.le.trans hu0.1.le) 3
      linarith
    have hprod : K * (mid ^ 3 - u2 ^ 3) ≤ slopeR u0 * (u0 ^ 3 - u2 ^ 3) :=
      mul_le_mul hslope_ge hcube_ge hdiff_pos.le (hKpos.le.trans hslope_ge)
    have hKeq : K * (mid ^ 3 - u2 ^ 3) = 6 * ipScalar p 1 + (mid ^ 3 - u2 ^ 3) := by
      dsimp [K]; field_simp [hdiff_pos.ne']
    linarith
  rcases hu''_ex with ⟨u'', hu2u'', hu''lt1, hu''bound⟩
  -- Define t' = u'^3 / 6 and t'' = u''^3 / 6
  set t' : ℝ := u' ^ 3 / 6
  set t'' : ℝ := u'' ^ 3 / 6
  have ht'_gt : p ^ 3 / 6 < t' := by
    have : p ^ 3 < u' ^ 3 := pow_lt_pow_left₀ hpu' hp0.le (by norm_num)
    dsimp [t']; linarith
  have ht'_lt_12 : t' < 1 / 12 := by
    have : u' ^ 3 < r0 ^ 3 := pow_lt_pow_left₀ (hu'u1.trans hu1r0) (hp0.le.trans hpu'.le) (by norm_num)
    rw [hr0_cube] at this; dsimp [t']; linarith
  have ht''_gt_12 : 1 / 12 < t'' := by
    have : r0 ^ 3 < u'' ^ 3 := pow_lt_pow_left₀ (hr0u2.trans hu2u'') (by linarith) (by norm_num)
    rw [hr0_cube] at this; dsimp [t'']; linarith
  have ht''_lt : t'' < 1 / 6 := by
    have : u'' ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ hu''lt1 (by linarith) (by norm_num)
    dsimp [t'']; linarith
  refine ⟨t', t'', ht'_gt, ht'_lt_12.trans ht''_gt_12, ht''_lt, ?_, ?_⟩
  · -- Part 1: Constant graphon solves (4.4) on (p^3/6, t') union (t'', 1/6)
    intro t ht_or
    have ht_pos : 0 < t := by
      rcases ht_or with h | h
      · exact (by positivity : (0 : ℝ) < p ^ 3 / 6).trans h.1
      · linarith [h.1]
    have ht16 : t < 1 / 6 := by
      rcases ht_or with h | h
      · exact h.2.trans (ht'_lt_12.trans (by norm_num))
      · exact h.2
    set u0 := (6 * t) ^ ((1 : ℝ) / 3)
    have hu0_cube : u0 ^ 3 = 6 * t := by
      dsimp [u0]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hu0_pos : 0 < u0 := Real.rpow_pos_of_pos (by linarith) _
    have hu0_lt1 : u0 < 1 := Real.rpow_lt_one (by linarith) (by linarith) (by norm_num)
    have hp_lt_u0 : p < u0 := by
      by_contra hle; push_neg at hle
      have h1 : u0 ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ hu0_pos.le hle 3
      rw [hu0_cube] at h1
      rcases ht_or with h | h
      · linarith [h.1]
      · have hp3 : p ^ 3 / 6 < 1 / 12 := by nlinarith [pow_lt_pow_left₀ hp_half hp0.le (by norm_num : 3 ≠ 0)]
        linarith [h.1]
    refine ⟨hu0_pos.le, hu0_lt1.le, ?_⟩
    apply constGraphon_mem_Fstar_of_support hp0 hp1 ht_pos ht16
    refine ⟨slopeR u0, ?_, ?_⟩
    · apply mul_pos (by positivity)
      apply Real.log_pos
      rw [one_lt_div (mul_pos hp0 (sub_pos.mpr hu0_lt1))]
      nlinarith
    · -- Show Psi(u) = ipScalar p u - (slopeR u0) * (u^3/6) >= Psi(u0) for all u in [0, 1]
      set β := slopeR u0
      let Ψ : ℝ → ℝ := fun u => ipScalar p u - β * (u ^ 3 / 6)
      have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 1) :=
        (continuousOn_ipScalar hp0 hp1).sub (by fun_prop)
      have hΨ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt Ψ ((u ^ 2 / 2) * (slopeR u - β)) u := by
        intro u hu
        have hd1 := hasDerivAt_ipScalar hp0 hp1 hu.1 hu.2
        have hd2 : HasDerivAt (fun x : ℝ => β * (x ^ 3 / 6)) (β * (u ^ 2 / 2)) u := by
          have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by
            refine ((hasDerivAt_id' u).pow 3).congr_deriv ?_; ring
          refine ((h3.div_const 6).const_mul β).congr_deriv ?_; ring
        have hsub := hd1.sub hd2
        refine hsub.congr_deriv ?_
        dsimp [slopeR]
        field_simp [hu.1.ne']
      have hβ_pos : 0 < β := by
        dsimp [β, slopeR]
        apply mul_pos (by positivity)
        apply Real.log_pos
        rw [one_lt_div (mul_pos hp0 (sub_pos.mpr hu0_lt1))]
        nlinarith
      -- Helper: if Ψ(u) >= Ψ(u0) for all u in [p, 1], then also for all u in [0, 1]
      suffices hge_p1 : ∀ u ∈ Set.Icc p 1, Ψ u0 ≤ Ψ u by
        intro u hu
        have hres : Ψ u0 ≤ Ψ u := by
          by_cases hup : p ≤ u
          · exact hge_p1 u ⟨hup, hu.2⟩
          · push_neg at hup
            have h1 : Ψ p ≤ Ψ u := by
              dsimp [Ψ]
              have hnn := ipScalar_nonneg hp0 hp1 hu.1 hu.2
              have hcube : u ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ hu.1 hup.le 3
              rw [ipScalar_self hp0 hp1]
              nlinarith
            exact (hge_p1 p ⟨le_rfl, hp1.le⟩).trans h1
        dsimp [Ψ] at hres
        have ht_eq : u0 ^ 3 / 6 = t := by rw [hu0_cube]; ring
        rw [ht_eq] at hres
        linarith
      rcases ht_or with hlt_case | hgt_case
      · -- Case t in (p^3/6, t'), so u0 in (p, u')
        have hu0_lt_u' : u0 < u' := by
          by_contra hge; push_neg at hge
          have : u' ^ 3 ≤ u0 ^ 3 := pow_le_pow_left₀ (hp0.le.trans hpu'.le) hge 3
          rw [hu0_cube] at this; dsimp [t'] at hlt_case; linarith [hlt_case.2]
        have hu0_lt_u1 : u0 < u1 := hu0_lt_u'.trans hu'u1
        have hu1_lt1 : u1 < 1 := hu1r0.trans (hr0_lt.trans (by norm_num))
        intro u hu
        by_cases h1 : u ≤ u0
        · have hanti : AntitoneOn Ψ (Set.Icc p u0) := by
            apply antitoneOn_of_deriv_nonpos (convex_Icc p u0)
            · exact hΨ_cont.mono (Set.Icc_subset_Icc hp0.le hu0_lt1.le)
            · intro x hx
              rw [interior_Icc] at hx
              exact (hΨ_deriv x ⟨hp0.trans hx.1, hx.2.trans hu0_lt1⟩).differentiableAt.differentiableWithinAt
            · intro x hx
              rw [interior_Icc] at hx
              rw [(hΨ_deriv x ⟨hp0.trans hx.1, hx.2.trans hu0_lt1⟩).deriv]
              have hle := hslopeR_mono1 ⟨hx.1.le, hx.2.le.trans hu0_lt_u1.le⟩ ⟨hp_lt_u0.le, hu0_lt_u1.le⟩ hx.2.le
              exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)
          exact hanti ⟨hu.1, h1⟩ ⟨hp_lt_u0.le, le_rfl⟩ h1
        · push_neg at h1
          by_cases h2 : u ≤ u1
          · have hinc : MonotoneOn Ψ (Set.Icc u0 u1) := by
              apply monotoneOn_of_deriv_nonneg (convex_Icc u0 u1)
              · exact hΨ_cont.mono (Set.Icc_subset_Icc hu0_pos.le hu1_lt1.le)
              · intro x hx
                rw [interior_Icc] at hx
                exact (hΨ_deriv x ⟨hu0_pos.trans hx.1, hx.2.trans hu1_lt1⟩).differentiableAt.differentiableWithinAt
              · intro x hx
                rw [interior_Icc] at hx
                rw [(hΨ_deriv x ⟨hu0_pos.trans hx.1, hx.2.trans hu1_lt1⟩).deriv]
                have hge := hslopeR_mono1 ⟨hp_lt_u0.le, hu0_lt_u1.le⟩ ⟨hp_lt_u0.le.trans hx.1.le, hx.2.le⟩ hx.1.le
                exact mul_nonneg (by positivity) (sub_nonneg.mpr hge)
            exact hinc ⟨le_rfl, hu0_lt_u1.le⟩ ⟨h1.le, h2⟩ h1.le
          · push_neg at h2
            -- u in (u1, 1]: ipScalar p u >= ipScalar p u1 >= ipScalar p u0 + β/6 >= Ψ u0 + β * u^3 / 6
            have hip_mono : ipScalar p u1 ≤ ipScalar p u :=
              (ipScalar_strictMonoOn_Icc hp0 hp1).monotoneOn ⟨hpu1.le, hu1_lt1.le⟩ hu h2.le
            have hbd := hu'bound u0 ⟨hp_lt_u0, hu0_lt_u'⟩
            have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ (hp0.le.trans hu.1) hu.2
            have hu03 : 0 ≤ u0 ^ 3 := pow_nonneg hu0_pos.le 3
            dsimp [Ψ, β] at hbd ⊢
            nlinarith
      · -- Case t in (t'', 1/6), so u0 in (u'', 1)
        have hu''_lt_u0 : u'' < u0 := by
          by_contra hle; push_neg at hle
          have : u0 ^ 3 ≤ u'' ^ 3 := pow_le_pow_left₀ hu0_pos.le hle 3
          rw [hu0_cube] at this; dsimp [t''] at hgt_case; linarith [hgt_case.1]
        have hu2_lt_u0 : u2 < u0 := hu2u''.trans hu''_lt_u0
        have hu2_pos : 0 < u2 := (by linarith : (0 : ℝ) < r0).trans hr0u2
        intro u hu
        by_cases h1 : u ≤ u2
        · -- u in [p, u2]: Ψ u >= -β u2^3/6, Ψ u0 <= ipScalar p 1 - β u0^3/6
          have hip_le1 : ipScalar p u0 ≤ ipScalar p 1 :=
            (ipScalar_strictMonoOn_Icc hp0 hp1).monotoneOn ⟨hp_lt_u0.le, hu0_lt1.le⟩ ⟨hp1.le, le_rfl⟩ hu0_lt1.le
          have hip_nn : 0 ≤ ipScalar p u := ipScalar_nonneg hp0 hp1 (hp0.le.trans hu.1) hu.2
          have hu3 : u ^ 3 ≤ u2 ^ 3 := pow_le_pow_left₀ (hp0.le.trans hu.1) h1 3
          have hbd := hu''bound u0 ⟨hu''_lt_u0, hu0_lt1⟩
          dsimp [Ψ, β] at hbd ⊢
          nlinarith
        · push_neg at h1
          by_cases h2 : u ≤ u0
          · have hanti : AntitoneOn Ψ (Set.Icc u2 u0) := by
              apply antitoneOn_of_deriv_nonpos (convex_Icc u2 u0)
              · exact hΨ_cont.mono (Set.Icc_subset_Icc hu2_pos.le hu0_lt1.le)
              · intro x hx
                rw [interior_Icc] at hx
                exact (hΨ_deriv x ⟨hu2_pos.trans hx.1, hx.2.trans hu0_lt1⟩).differentiableAt.differentiableWithinAt
              · intro x hx
                rw [interior_Icc] at hx
                rw [(hΨ_deriv x ⟨hu2_pos.trans hx.1, hx.2.trans hu0_lt1⟩).deriv]
                have hle := hslopeR_mono2 ⟨hx.1.le, hx.2.trans hu0_lt1⟩ ⟨hu2_lt_u0.le, hu0_lt1⟩ hx.2.le
                exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)
            exact hanti ⟨h1.le, h2⟩ ⟨hu2_lt_u0.le, le_rfl⟩ h2
          · push_neg at h2
            have hinc : MonotoneOn Ψ (Set.Icc u0 1) := by
              apply monotoneOn_of_deriv_nonneg (convex_Icc u0 1)
              · exact hΨ_cont.mono (Set.Icc_subset_Icc hu0_pos.le le_rfl)
              · intro x hx
                rw [interior_Icc] at hx
                exact (hΨ_deriv x ⟨hu0_pos.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
              · intro x hx
                rw [interior_Icc] at hx
                rw [(hΨ_deriv x ⟨hu0_pos.trans hx.1, hx.2⟩).deriv]
                have hge := hslopeR_mono2 ⟨hu2_lt_u0.le, hu0_lt1⟩ ⟨hu2_lt_u0.le.trans hx.1.le, hx.2⟩ hx.1.le
                exact mul_nonneg (by positivity) (sub_nonneg.mpr hge)
            exact hinc ⟨le_rfl, hu0_lt1.le⟩ ⟨h2.le, hu.2⟩ h2.le
  · -- Part 2: At t0 = 1/12 in (t', t''), no optimizer is a.e. constant
    refine ⟨{1 / 12}, Set.singleton_nonempty _, by rw [Set.singleton_subset_iff]; exact ⟨ht'_lt_12, ht''_gt_12⟩, ?_⟩
    intro t ht f hf hconst
    rw [Set.mem_singleton_iff] at ht
    subst ht
    rcases hconst with ⟨c, hc⟩
    have hc_range : 0 ≤ c ∧ c ≤ 1 := by
      have hex : ∃ z, f.toFun z = c := hc.exists
      rcases hex with ⟨z, hz⟩
      rw [← hz]
      exact ⟨f.nonneg z, f.le_one z⟩
    have hT_f : triangleDensity f = c ^ 3 / 6 := by
      have hT_eq : triangleDensity f = triangleDensity (constGraphon c hc_range.1 hc_range.2) := by
        have hL1 : ∫ z, |f.toFun z - (constGraphon c hc_range.1 hc_range.2).toFun z| ∂μ01sq = 0 := by
          have hae : (fun z => |f.toFun z - (constGraphon c hc_range.1 hc_range.2).toFun z|) =ᵐ[μ01sq]
              (fun _ => (0 : ℝ)) := by
            filter_upwards [hc] with z hz
            simp [constGraphon, hz]
          rw [integral_congr_ae hae, integral_zero]
        have hle := abs_triangleDensity_sub_le_L1 f (constGraphon c hc_range.1 hc_range.2)
        rw [hL1, mul_zero, abs_le] at hle
        linarith
      rw [hT_eq, triangleDensity_const]
    have hIp_f : IpGraphon p f = ipScalar p c := by
      dsimp [IpGraphon]
      have hae : (fun z => ipScalar p (f.toFun z)) =ᵐ[μ01sq] (fun _ => ipScalar p c) := by
        filter_upwards [hc] with z hz; rw [hz]
      rw [integral_congr_ae hae, integral_const]
      simp
    have hr0_le_c : r0 ≤ c := by
      by_contra hlt; push_neg at hlt
      have : c ^ 3 < r0 ^ 3 := pow_lt_pow_left₀ hlt hc_range.1 (by norm_num)
      rw [hr0_cube] at this
      linarith [hf.1, hT_f]
    have hip_c_ge : ipScalar p r0 ≤ ipScalar p c :=
      (ipScalar_strictMonoOn_Icc hp0 hp1).monotoneOn ⟨hp_lt_r0.le, hr0_lt.le.trans (by norm_num)⟩
        ⟨hp_lt_r0.le.trans hr0_le_c, hc_range.2⟩ hr0_le_c
    have hclique_T : (1 / 12 : ℝ) ≤ triangleDensity (cliqueGraphon r0) := by
      rw [triangleDensity_cliqueGraphon (by linarith) (by linarith), hr0_cube]; norm_num
    have hphi_le : phi p (1 / 12) ≤ IpGraphon p (cliqueGraphon r0) := phi_le_Ip hp0 hp1 hclique_T
    have hclique_Ip : IpGraphon p (cliqueGraphon r0) < ipScalar p r0 := by
      rw [IpGraphon_cliqueGraphon hp0 hp1 (by linarith) (by linarith), ipScalar_one, ipScalar_zero]
      -- Lower bound ipScalar p r0: (1/2) r0 log(1/p) - (1/2) log 2
      have hlog_p : (22 : ℝ) * Real.log 2 ≤ Real.log (1 / p) := by
        have h1 : (2 : ℝ) ^ 22 ≤ 1 / p := by
          rw [le_div_iff₀ hp0]
          have : p * (2 : ℝ) ^ 22 ≤ (1 / (2 : ℝ) ^ 22) * (2 : ℝ) ^ 22 :=
            mul_le_mul_of_nonneg_right hple (by positivity)
          linarith [show (1 / (2 : ℝ) ^ 22) * (2 : ℝ) ^ 22 = (1 : ℝ) by norm_num]
        have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 22) h1
        rwa [Real.log_pow] at h2
      have hlog_1p : Real.log (1 / (1 - p)) ≤ Real.log 2 := by
        apply Real.log_le_log (div_pos zero_lt_one (sub_pos.mpr hp1))
        rw [div_le_iff₀ (sub_pos.mpr hp1)]
        linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hentropy : -Real.log 2 ≤ r0 * Real.log r0 + (1 - r0) * Real.log (1 - r0) := by
        -- By concavity / log x <= x - 1: r0 log(1/(2 r0)) + (1-r0) log(1/(2(1-r0))) <= r0*(1/(2r0) - 1) + (1-r0)*(1/(2(1-r0)) - 1) = 0
        have hr0_pos : 0 < r0 := by linarith
        have h1r0_pos : 0 < 1 - r0 := by linarith
        have h1 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one (mul_pos (by norm_num : (0 : ℝ) < 2) hr0_pos))
        have h2 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one (mul_pos (by norm_num : (0 : ℝ) < 2) h1r0_pos))
        have hm1 : r0 * Real.log (1 / (2 * r0)) ≤ 1 / 2 - r0 := by
          have := mul_le_mul_of_nonneg_left h1 hr0_pos.le
          have halg : r0 * (1 / (2 * r0) - 1) = 1 / 2 - r0 := by field_simp [hr0_pos.ne']
          linarith
        have hm2 : (1 - r0) * Real.log (1 / (2 * (1 - r0))) ≤ 1 / 2 - (1 - r0) := by
          have := mul_le_mul_of_nonneg_left h2 h1r0_pos.le
          have halg : (1 - r0) * (1 / (2 * (1 - r0)) - 1) = 1 / 2 - (1 - r0) := by field_simp [h1r0_pos.ne']
          linarith
        have hl1 : Real.log (1 / (2 * r0)) = -Real.log 2 - Real.log r0 := by
          rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hr0_pos.ne']; ring
        have hl2 : Real.log (1 / (2 * (1 - r0))) = -Real.log 2 - Real.log (1 - r0) := by
          rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1r0_pos.ne']; ring
        rw [hl1] at hm1; rw [hl2] at hm2
        linarith
      have hip_r0_lb : (1 / 2 : ℝ) * r0 * Real.log (1 / p) - (1 / 2 : ℝ) * Real.log 2 ≤ ipScalar p r0 := by
        rw [ipScalar_eq_raw]
        have hr0_pos : 0 < r0 := by linarith
        have h1r0_pos : 0 < 1 - r0 := by linarith
        have h1 : Real.log (r0 / p) = Real.log r0 + Real.log (1 / p) := by
          rw [Real.log_div hr0_pos.ne' hp0.ne', one_div, Real.log_inv]; ring
        have h2 : Real.log ((1 - r0) / (1 - p)) = Real.log (1 - r0) + Real.log (1 / (1 - p)) := by
          rw [Real.log_div h1r0_pos.ne' (sub_pos.mpr hp1).ne', one_div, Real.log_inv]; ring
        have hlog1p_nn : 0 ≤ Real.log (1 / (1 - p)) :=
          Real.log_nonneg ((one_le_div (sub_pos.mpr hp1)).mpr (by linarith))
        rw [h1, h2]
        nlinarith
      have hdiff_r : (1 / 10 : ℝ) < r0 - r0 ^ 2 := by nlinarith
      have hr02_le1 : r0 ^ 2 ≤ 1 := by nlinarith
      nlinarith
    linarith [hf.2]

end Audit.A2945
