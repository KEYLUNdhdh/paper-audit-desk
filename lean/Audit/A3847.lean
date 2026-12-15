import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847

open MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Topology

noncomputable def lMAPE (p y : ℝ) : ENNReal :=
  if y = 0 then (if p = 0 then 1 else ⊤) else ENNReal.ofReal (|p - y| / |y|)

def lMAE (p y : ℝ) : ℝ := |p - y|

noncomputable def J_ennreal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Ω → ℝ) (m : ℝ) : ENNReal := ∫⁻ ω, lMAPE m (T ω) ∂μ

noncomputable def prop1Cond {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Ω → ℝ) : Prop :=
  μ {ω | T ω = 0} = 0 ∧
  (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) *
    μ {ω | T ω ∈ Set.Ioc (1 / ((k + 2 : ℕ) : ℝ)) (1 / ((k + 1 : ℕ) : ℝ))}) < ⊤ ∧
  (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) *
    μ {ω | T ω ∈ Set.Ico (-1 / ((k + 1 : ℕ) : ℝ)) (-1 / ((k + 2 : ℕ) : ℝ))}) < ⊤

noncomputable def coveringNumber {α : Type*} (ε : ℝ) (F : Set α)
    (κ : α → α → ℝ) : ENat :=
  sInf {p : ENat | ∃ C : Finset α, (C : Set α) ⊆ F ∧ (C.card : ENat) = p ∧
    ∀ f ∈ F, ∃ c ∈ C, κ f c < ε}

noncomputable def H_MAPE_fun {d : ℕ} (g : (Fin d → ℝ) → ℝ)
    (z : (Fin d → ℝ) × ℝ) : ENNReal := lMAPE (g z.1) z.2

noncomputable def H_MAPE_real {d : ℕ} (g : (Fin d → ℝ) → ℝ)
    (z : (Fin d → ℝ) × ℝ) : ℝ := |g z.1 - z.2| / |z.2|

def H_MAE_fun {d : ℕ} (g : (Fin d → ℝ) → ℝ)
    (z : (Fin d → ℝ) × ℝ) : ℝ := lMAE (g z.1) z.2

def shatters {Z : Type*} (F : Set (Z → Bool)) (S : Finset Z) : Prop :=
  ∀ θ : S → Bool, ∃ f ∈ F, ∀ z : S, f z.1 = θ z

noncomputable def vcDim {Z : Type*} (F : Set (Z → Bool)) : ENat :=
  sSup {k : ENat | ∃ S : Finset Z, (S.card : ENat) = k ∧ shatters F S}

noncomputable def H_plus_MAPE {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ)) :
    Set (((Fin d → ℝ) × ℝ × ℝ) → Bool) :=
  {h | ∃ g ∈ G, h = fun z => decide (ENNReal.ofReal z.2.2 ≤ lMAPE (g z.1) z.2.1)}

noncomputable def H_plus_MAE {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ)) :
    Set (((Fin d → ℝ) × ℝ × ℝ) → Bool) :=
  {h | ∃ g ∈ G, h = fun z => decide (z.2.2 ≤ |g z.1 - z.2.1|)}

noncomputable def dist_sup_YL {d : ℕ} (Y_L : ℝ)
    (h₁ h₂ : (Fin d → ℝ) × ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin d → ℝ, ∃ y : ℝ,
    Y_L ≤ |y| ∧ r = |h₁ (x, y) - h₂ (x, y)|}

noncomputable def dist_sup_all {d : ℕ}
    (h₁ h₂ : (Fin d → ℝ) × ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ z : (Fin d → ℝ) × ℝ, r = |h₁ z - h₂ z|}

noncomputable def dist_Lp {d n : ℕ} (p : ℝ) (D : Fin n → (Fin d → ℝ) × ℝ)
    (h₁ h₂ : (Fin d → ℝ) × ℝ → ℝ) : ℝ :=
  ((1 / (n : ℝ)) * ∑ i : Fin n, |h₁ (D i) - h₂ (D i)| ^ p) ^ (1 / p)

noncomputable def minResponse {d n : ℕ} (hn : 1 ≤ n)
    (D : Fin n → (Fin d → ℝ) × ℝ) : ℝ :=
  (Finset.univ.image (fun i : Fin n => |(D i).2|)).min'
    (by classical
        exact Finset.Nonempty.image ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _)

def claim_1 : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℝ), Measurable T →
    ((∀ m : ℝ, J_ennreal μ T m < ⊤) ↔ prop1Cond μ T) ∧
    (¬ prop1Cond μ T → ∀ m : ℝ, m ≠ 0 → J_ennreal μ T m = ⊤)

def claim_2 : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℝ), Measurable T → prop1Cond μ T →
    ConvexOn ℝ Set.univ (fun m => (J_ennreal μ T m).toReal) ∧
    ∃ m₀ : ℝ, ∀ m : ℝ, (J_ennreal μ T m₀).toReal ≤ (J_ennreal μ T m).toReal

def claim_3 : Prop :=
  ∀ (d : ℕ) (G : Set ((Fin d → ℝ) → ℝ)),
    (∃ M : ℝ, ∀ g ∈ G, ∀ x, |g x| ≤ M) →
    ∀ Y_L : ℝ, 0 < Y_L → ∀ ε : ℝ, 0 < ε →
    coveringNumber ε (H_MAPE_real '' G) (dist_sup_YL Y_L) ≤
    coveringNumber (ε * Y_L) (H_MAE_fun '' G) dist_sup_all

def claim_4 : Prop :=
  ∀ (d n : ℕ) (hn : 1 ≤ n) (G : Set ((Fin d → ℝ) → ℝ))
    (D : Fin n → (Fin d → ℝ) × ℝ), (∀ i, (D i).2 ≠ 0) →
    ∀ p : ℝ, 1 ≤ p → ∀ ε : ℝ, 0 < ε →
    coveringNumber ε (H_MAPE_real '' G) (dist_Lp p D) ≤
    coveringNumber (ε * minResponse hn D) (H_MAE_fun '' G) (dist_Lp p D)

def claim_5 : Prop :=
  ∀ (d : ℕ) (G : Set ((Fin d → ℝ) → ℝ)),
    vcDim (H_plus_MAPE G) ≤ vcDim (H_plus_MAE G)

noncomputable def riskMAPE {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (Z : Ω → (Fin d → ℝ) × ℝ) (g : (Fin d → ℝ) → ℝ) : ENNReal :=
  ∫⁻ ω, lMAPE (g (Z ω).1) (Z ω).2 ∂P

noncomputable def optRiskMAPE {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (Z : Ω → (Fin d → ℝ) × ℝ) : ENNReal :=
  ⨅ (g : (Fin d → ℝ) → ℝ) (_ : Measurable g), riskMAPE P Z g

noncomputable def empRiskMAPE {Ω : Type*} {d : ℕ} (n : ℕ)
    (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (ω : Ω) (g : (Fin d → ℝ) → ℝ) : ENNReal :=
  (n : ENNReal)⁻¹ * ∑ i ∈ Finset.range n, lMAPE (g (Z i ω).1) (Z i ω).2

noncomputable def modelBound {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ g ∈ G, ∃ x, r = |g x|}

def claim_6 : Prop :=
  ∀ (d : ℕ) (Y_L : ℝ), 0 < Y_L →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → (Fin d → ℝ) × ℝ),
    (∀ i, Measurable (Z i)) → ProbabilityTheory.iIndepFun Z P →
    (∀ i, ProbabilityTheory.IdentDistrib (Z i) (Z 0) P P) →
    (∀ᵐ ω ∂P, Y_L ≤ |(Z 0 ω).2|) →
  ∀ G : ℕ → Set ((Fin d → ℝ) → ℝ),
    (∀ n g, g ∈ G n → Measurable g) →
    (∀ n, G n ⊆ G (n + 1)) →
    (∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
      (f : (Fin d → ℝ) → ℝ), Integrable f μ →
      ∀ ε : ℝ, 0 < ε → ∃ n, ∃ g ∈ G n, ∫ x, |g x - f x| ∂μ < ε) →
    (∀ n, vcDim (H_plus_MAPE (G n)) < ⊤) →
    (∀ n, ∃ M : ℝ, ∀ g ∈ G n, ∀ x, |g x| ≤ M) →
    Tendsto (fun n => ((vcDim (H_plus_MAPE (G n))).toNat : ℝ) *
      modelBound (G n) ^ 2 * Real.log (modelBound (G n)) / (n + 1 : ℕ))
      atTop (nhds 0) →
    (∃ δ : ℝ, 0 < δ ∧ Tendsto (fun n =>
      ((n + 1 : ℕ) : ℝ) ^ (1 - δ) / modelBound (G n) ^ 2) atTop atTop) →
  ∀ g_hat : ℕ → Ω → ((Fin d → ℝ) → ℝ),
    (∀ n ω, g_hat n ω ∈ G n ∧ ∀ g ∈ G n,
      empRiskMAPE (n + 1) Z ω (g_hat n ω) ≤ empRiskMAPE (n + 1) Z ω g) →
    ∀ᵐ ω ∂P, Tendsto (fun n => riskMAPE P (Z 0) (g_hat n ω))
      atTop (nhds (optRiskMAPE P (Z 0)))

theorem covering_image_le {α β : Type*} (F : Set α) (T : α → β)
    (κ : α → α → ℝ) (metricB : β → β → ℝ) (ε a : ℝ) (ha : 0 < a)
    (hcontract : ∀ f ∈ F, ∀ g ∈ F, metricB (T f) (T g) ≤ κ f g / a) :
    coveringNumber ε (T '' F) metricB ≤ coveringNumber (ε * a) F κ := by
  classical
  unfold coveringNumber
  apply le_sInf
  rintro p ⟨C, hC, rfl, hcover⟩
  refine le_trans (sInf_le (a := ((C.image T).card : ENat)) ?_) ?_
  · refine ⟨C.image T, ?_, rfl, ?_⟩
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩
      exact ⟨c, hC hc, rfl⟩
    · rintro b ⟨f, hf, rfl⟩
      rcases hcover f hf with ⟨c, hc, hdist⟩
      exact ⟨T c, Finset.mem_image.mpr ⟨c, hc, rfl⟩,
        lt_of_le_of_lt (hcontract f hf c (hC hc)) ((div_lt_iff₀ ha).mpr hdist)⟩
  · exact_mod_cast Finset.card_image_le

noncomputable def divideResponse {d : ℕ} (h : (Fin d → ℝ) × ℝ → ℝ)
    (z : (Fin d → ℝ) × ℝ) : ℝ := h z / |z.2|

theorem divideResponse_image {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ)) :
    divideResponse '' (H_MAE_fun '' G) = H_MAPE_real '' G := by
  ext h
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨H_MAE_fun g, ⟨g, hg, rfl⟩, rfl⟩

theorem mae_diff_bound {d : ℕ} (g₁ g₂ : (Fin d → ℝ) → ℝ) (M : ℝ)
    (h₁ : ∀ x, |g₁ x| ≤ M) (h₂ : ∀ x, |g₂ x| ≤ M)
    (z : (Fin d → ℝ) × ℝ) :
    |H_MAE_fun g₁ z - H_MAE_fun g₂ z| ≤ 2 * M := by
  unfold H_MAE_fun lMAE
  calc
    _ ≤ |(g₁ z.1 - z.2) - (g₂ z.1 - z.2)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |g₁ z.1 - g₂ z.1| := by congr 1; ring
    _ ≤ |g₁ z.1| + |g₂ z.1| := abs_sub _ _
    _ ≤ 2 * M := by linarith [h₁ z.1, h₂ z.1]

theorem prove_claim_3 : claim_3 := by
  intro d G hG Y hY ε hε
  rcases hG with ⟨M, hM⟩
  rw [← divideResponse_image]
  apply covering_image_le _ _ _ _ _ _ hY
  rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
  have hb : BddAbove {r : ℝ | ∃ z : (Fin d → ℝ) × ℝ,
      r = |H_MAE_fun g₁ z - H_MAE_fun g₂ z|} := by
    refine ⟨2 * M, ?_⟩
    rintro r ⟨z, rfl⟩
    exact mae_diff_bound g₁ g₂ M (hM g₁ hg₁) (hM g₂ hg₂) z
  have hnonneg : 0 ≤ dist_sup_all (H_MAE_fun g₁) (H_MAE_fun g₂) :=
    (abs_nonneg _).trans (le_csSup hb ⟨((fun _ => 0), 0), rfl⟩)
  apply csSup_le
  · exact ⟨_, (fun _ => 0), Y, by simpa [abs_of_pos hY], rfl⟩
  · rintro r ⟨x, y, hy, rfl⟩
    have hypos : 0 < |y| := hY.trans_le hy
    simp only [divideResponse, ← sub_div, abs_div, abs_abs]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hY hy).trans
      (div_le_div_of_nonneg_right (le_csSup hb ⟨(x, y), rfl⟩) hY.le)

theorem lp_divide_le {d n : ℕ} (D : Fin n → (Fin d → ℝ) × ℝ)
    (p a : ℝ) (hp : 0 < p) (ha : 0 < a) (hD : ∀ i, a ≤ |(D i).2|)
    (f g : (Fin d → ℝ) × ℝ → ℝ) :
    dist_Lp p D (divideResponse f) (divideResponse g) ≤ dist_Lp p D f g / a := by
  have hsum : (∑ i : Fin n,
      |divideResponse f (D i) - divideResponse g (D i)| ^ p) ≤
      (∑ i : Fin n, |f (D i) - g (D i)| ^ p) / a ^ p := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Real.div_rpow (abs_nonneg _) ha.le]
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
    simp only [divideResponse, ← sub_div, abs_div, abs_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ha (hD i)
  have hbase : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |f (D i) - g (D i)| ^ p :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _))
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (n : ℝ) by positivity)
  unfold dist_Lp
  calc
    _ ≤ ((1 / (n : ℝ)) * ((∑ i : Fin n, |f (D i) - g (D i)| ^ p) / a ^ p)) ^ (1 / p) :=
      Real.rpow_le_rpow (by positivity) hmul (by positivity)
    _ = (((1 / (n : ℝ)) * ∑ i : Fin n, |f (D i) - g (D i)| ^ p) / a ^ p) ^ (1 / p) := by
      rw [mul_div_assoc]
    _ = _ := by
      rw [Real.div_rpow hbase (Real.rpow_nonneg ha.le _),
        ← Real.rpow_mul ha.le, mul_one_div_cancel hp.ne', Real.rpow_one]

theorem prove_claim_4 : claim_4 := by
  classical
  intro d n hn G D hD p hp ε hε
  have hmem : ∀ i : Fin n, |(D i).2| ∈
      Finset.univ.image (fun i : Fin n => |(D i).2|) :=
    fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hmin : 0 < minResponse hn D := by
    unfold minResponse
    rcases Finset.mem_image.mp (Finset.min'_mem
      (Finset.univ.image (fun i : Fin n => |(D i).2|)) _) with ⟨i, hi, heq⟩
    rw [← heq]
    exact abs_pos.mpr (hD i)
  have hle : ∀ i, minResponse hn D ≤ |(D i).2| := by
    intro i
    exact Finset.min'_le _ _ (hmem i)
  rw [← divideResponse_image]
  apply covering_image_le _ _ _ _ _ _ hmin
  intro f hf g hg
  exact lp_divide_le D p _ (by linarith) hmin hle f g

theorem finite_threshold_transfer {I : Type*} [Fintype I]
    (g : I → ℝ) (b : I → Bool) (y t : ℝ)
    (hb : ∀ i, decide (ENNReal.ofReal t ≤ lMAPE (g i) y) = b i)
    (hfalse : ∃ i, b i = false) (htrue : ∃ i, b i = true) :
    ∃ u : ℝ, ∀ i, decide (u ≤ |g i - y|) = b i := by
  classical
  by_cases hy : y = 0
  · subst y
    have ht : 1 < t := by
      rcases hfalse with ⟨i, hi⟩
      have hn : ¬ ENNReal.ofReal t ≤ lMAPE (g i) 0 := by
        simpa [hi] using hb i
      by_contra ht
      apply hn
      have ht' : ENNReal.ofReal t ≤ 1 := ENNReal.ofReal_le_one.mpr (le_of_not_gt ht)
      exact ht'.trans (by simp only [lMAPE, ite_true]; split_ifs <;> simp)
    have hz : ∀ i, b i = false → g i = 0 := by
      intro i hi
      by_contra hg
      simpa [lMAPE, hg, hi] using hb i
    have hnz : ∀ i, b i = true → g i ≠ 0 := by
      intro i hi hg
      have hn : ¬ ENNReal.ofReal t ≤ 1 := by
        simpa only [ENNReal.ofReal_le_one] using (not_le.mpr ht)
      exact hn (by simpa [lMAPE, hg, hi] using hb i)
    let A : Finset I := Finset.univ.filter (fun i => b i = true)
    have hA : A.Nonempty := by
      rcases htrue with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨i₀, hi₀, hmin⟩ := A.exists_min_image (fun i => |g i|) hA
    have hpos : 0 < |g i₀| := abs_pos.mpr (hnz i₀ (Finset.mem_filter.mp hi₀).2)
    refine ⟨|g i₀|, ?_⟩
    intro i
    cases hbi : b i
    · simp [hz i hbi, hnz i₀ (Finset.mem_filter.mp hi₀).2]
    · have hle := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩)
      simpa using hle
  · refine ⟨|y| * t, ?_⟩
    intro i
    rw [← hb i]
    congr 1
    simp only [lMAPE, if_neg hy,
      ENNReal.ofReal_le_ofReal_iff (div_nonneg (abs_nonneg _) (abs_nonneg _))]
    rw [le_div_iff₀ (abs_pos.mpr hy), mul_comm t]

theorem shatters_mape_transfer {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ))
    (S : Finset ((Fin d → ℝ) × ℝ × ℝ)) (hS : shatters (H_plus_MAPE G) S) :
    ∃ W : Finset ((Fin d → ℝ) × ℝ × ℝ), W.card = S.card ∧ shatters (H_plus_MAE G) W := by
  classical
  have hw : ∀ θ : S → Bool, ∃ g ∈ G, ∀ v : S,
      decide (ENNReal.ofReal v.val.2.2 ≤ lMAPE (g v.val.1) v.val.2.1) = θ v := by
    intro θ
    obtain ⟨h, ⟨g, hg, rfl⟩, hh⟩ := hS θ
    exact ⟨g, hg, hh⟩
  choose g hg hlabel using hw
  have hth : ∀ v : S, ∃ u : ℝ, ∀ θ : S → Bool,
      decide (u ≤ |g θ v.val.1 - v.val.2.1|) = θ v := by
    intro v
    exact finite_threshold_transfer (fun θ => g θ v.val.1) (fun θ => θ v)
      v.val.2.1 v.val.2.2 (fun θ => hlabel θ v)
      ⟨fun _ => false, rfl⟩ ⟨fun _ => true, rfl⟩
  choose u hu using hth
  let φ : S → (Fin d → ℝ) × ℝ × ℝ := fun v => (v.val.1, v.val.2.1, u v)
  have hφ : Function.Injective φ := by
    intro v w heq
    by_contra hne
    let θ : S → Bool := fun z => decide (z = v)
    have hv := hu v θ
    have hw' := hu w θ
    have hs : decide ((φ v).2.2 ≤ |g θ (φ v).1 - (φ v).2.1|) =
        decide ((φ w).2.2 ≤ |g θ (φ w).1 - (φ w).2.1|) := congrArg
          (fun z => decide (z.2.2 ≤ |g θ z.1 - z.2.1|)) heq
    rw [hv, hw'] at hs
    simpa [θ, Ne.symm hne] using hs
  let W := S.attach.image φ
  have hmem : ∀ v : S, φ v ∈ W := fun v =>
    Finset.mem_image.mpr ⟨v, Finset.mem_attach _ _, rfl⟩
  refine ⟨W, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hφ, Finset.card_attach]
  · intro β
    let θ : S → Bool := fun v => β ⟨φ v, hmem v⟩
    refine ⟨(fun z => decide (z.2.2 ≤ |g θ z.1 - z.2.1|)), ⟨g θ, hg θ, rfl⟩, ?_⟩
    intro z
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp z.property
    have hz : (⟨φ v, hmem v⟩ : W) = z := Subtype.ext heq
    simpa only [← heq, ← hz] using hu v θ

theorem prove_claim_5 : claim_5 := by
  intro d G
  apply sSup_le
  rintro k ⟨S, rfl, hS⟩
  obtain ⟨W, hcard, hW⟩ := shatters_mape_transfer G S hS
  exact le_sSup ⟨W, by rw [hcard], hW⟩

noncomputable def reciprocalBin (k : ℕ) : Set ℝ :=
  Set.Ioc (1 / ((k + 2 : ℕ) : ℝ)) (1 / ((k + 1 : ℕ) : ℝ))

theorem reciprocalBin_inverse {k : ℕ} {x : ℝ} (hx : x ∈ reciprocalBin k) :
    0 < x ∧ (k + 1 : ℕ) ≤ 1 / x ∧ 1 / x < (k + 2 : ℕ) := by
  have h₁ : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have h₂ : (0 : ℝ) < (k + 2 : ℕ) := by positivity
  have hxpos : 0 < x := (one_div_pos.mpr h₂).trans hx.1
  refine ⟨hxpos, ?_, ?_⟩
  · apply (le_div_iff₀ hxpos).mpr
    nlinarith [(le_div_iff₀ h₁).mp hx.2]
  · apply (div_lt_iff₀ hxpos).mpr
    nlinarith [(div_lt_iff₀ h₂).mp hx.1]

theorem reciprocalBin_unique {k j : ℕ} {x : ℝ}
    (hk : x ∈ reciprocalBin k) (hj : x ∈ reciprocalBin j) : k = j := by
  obtain ⟨_, hk₁, hk₂⟩ := reciprocalBin_inverse hk
  obtain ⟨_, hj₁, hj₂⟩ := reciprocalBin_inverse hj
  have : (k : ℝ) < j + 1 ∧ (j : ℝ) < k + 1 := by
    push_cast at *
    constructor <;> linarith
  have : k < j + 1 ∧ j < k + 1 := by exact_mod_cast this
  omega

theorem reciprocalBin_exists {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    ∃ k : ℕ, x ∈ reciprocalBin k := by
  have hinv : 1 ≤ 1 / x := (le_div_iff₀ hx).mpr (by linarith)
  have hf : 1 ≤ ⌊1 / x⌋₊ := (Nat.one_le_floor_iff _).mpr hinv
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ⌊1 / x⌋₊ ≠ 0)
  have hl := Nat.floor_le (by positivity : 0 ≤ 1 / x)
  have hu := Nat.lt_floor_add_one (1 / x)
  rw [hk] at hl hu
  refine ⟨k, ?_, ?_⟩
  · apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (k + 2 : ℕ))).mpr
    have := (div_lt_iff₀ hx).mp hu
    push_cast at *
    nlinarith
  · apply (le_div_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℕ))).mpr
    have := (le_div_iff₀ hx).mp hl
    push_cast at *
    nlinarith

noncomputable def binWeight (x : ℝ) : ENNReal :=
  ∑' k : ℕ, (reciprocalBin k).indicator (fun _ => ((k + 1 : ℕ) : ENNReal)) x

theorem binWeight_eq {k : ℕ} {x : ℝ} (hx : x ∈ reciprocalBin k) :
    binWeight x = (k + 1 : ℕ) := by
  classical
  unfold binWeight
  rw [tsum_eq_single k]
  · simp [hx]
  · intro j hj
    apply Set.indicator_of_notMem
    intro hxj
    exact hj (reciprocalBin_unique hxj hx)

theorem binWeight_le (x : ℝ) : binWeight x ≤ ENNReal.ofReal (1 / |x|) := by
  classical
  by_cases h : ∃ k, x ∈ reciprocalBin k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨hx, hle, _⟩ := reciprocalBin_inverse hk
    rw [binWeight_eq hk, abs_of_pos hx, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hle
  · have hz : binWeight x = 0 := by
      apply ENNReal.tsum_eq_zero.mpr
      intro k
      exact Set.indicator_of_notMem (fun hk => h ⟨k, hk⟩) _
    rw [hz]
    exact bot_le

theorem inverse_le_binWeight (x : ℝ) :
    ENNReal.ofReal (1 / |x|) ≤ 1 + 2 * (binWeight x + binWeight (-x)) := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  by_cases hx₁ : 1 < |x|
  · apply le_trans (b := 1)
    · exact ENNReal.ofReal_le_one.mpr ((div_le_one (abs_pos.mpr hx)).mpr hx₁.le)
    · exact le_add_right le_rfl
  · have hpos : 0 < |x| := abs_pos.mpr hx
    obtain ⟨k, hk⟩ := reciprocalBin_exists hpos (le_of_not_gt hx₁)
    have hupper := (reciprocalBin_inverse hk).2.2.le
    have hreal : 1 / |x| ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
      push_cast at *
      linarith
    have hsum : ((k + 1 : ℕ) : ENNReal) ≤ binWeight x + binWeight (-x) := by
      rcases le_or_gt 0 x with hx' | hx'
      · rw [abs_of_nonneg hx'] at hk
        rw [binWeight_eq hk]
        exact le_add_right le_rfl
      · rw [abs_of_neg hx'] at hk
        rw [binWeight_eq hk]
        exact le_add_left le_rfl
    calc
      _ ≤ ENNReal.ofReal (2 * ((k + 1 : ℕ) : ℝ)) := ENNReal.ofReal_le_ofReal hreal
      _ = 2 * ((k + 1 : ℕ) : ENNReal) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; norm_num
      _ ≤ 2 * (binWeight x + binWeight (-x)) := by gcongr
      _ ≤ _ := le_add_left le_rfl

theorem measurable_binWeight : Measurable binWeight := by
  apply Measurable.tsum
  intro k
  exact measurable_const.indicator measurableSet_Ioc

theorem integral_binWeight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → ℝ) (hT : Measurable T) :
    (∫⁻ ω, binWeight (T ω) ∂μ) =
    ∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) * μ {ω | T ω ∈ reciprocalBin k} := by
  unfold binWeight
  rw [lintegral_tsum]
  · congr 1
    funext k
    exact lintegral_indicator_const (measurableSet_Ioc.preimage hT) _
  · intro k
    exact ((measurable_const.indicator measurableSet_Ioc).comp hT).aemeasurable

noncomputable def invResponse (t : ℝ) : ENNReal := ENNReal.ofReal (1 / |t|)

theorem measurable_invResponse : Measurable invResponse :=
  (measurable_const.div measurable_id.abs).ennreal_ofReal

theorem prop1Cond_iff_inverse {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : Ω → ℝ) (hT : Measurable T) :
    prop1Cond μ T ↔ μ {ω | T ω = 0} = 0 ∧ (∫⁻ ω, invResponse (T ω) ∂μ) < ⊤ := by
  have hneg : ∀ k : ℕ, {ω | -T ω ∈ reciprocalBin k} =
      {ω | T ω ∈ Set.Ico (-1 / ((k + 1 : ℕ) : ℝ)) (-1 / ((k + 2 : ℕ) : ℝ))} := by
    intro k
    ext ω
    simp only [Set.mem_setOf_eq, reciprocalBin, Set.mem_Ioc, Set.mem_Ico, neg_div]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hplus := integral_binWeight μ T hT
  dsimp only [reciprocalBin] at hplus
  have hminus := integral_binWeight μ (fun ω => -T ω) hT.neg
  simp_rw [hneg] at hminus
  constructor
  · rintro ⟨hz, hp, hn⟩
    refine ⟨hz, lt_of_le_of_lt (lintegral_mono (fun ω => inverse_le_binWeight (T ω))) ?_⟩
    rw [lintegral_add_left measurable_const,
      lintegral_const_mul _ (show Measurable (fun ω => binWeight (T ω) + binWeight (-T ω)) from
        (measurable_binWeight.comp hT).add (measurable_binWeight.comp hT.neg)),
      lintegral_add_left (show Measurable (fun ω => binWeight (T ω)) from
        measurable_binWeight.comp hT), hplus, hminus]
    simp only [lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨(by norm_num),
      ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hp, hn⟩)⟩
  · rintro ⟨hz, hi⟩
    refine ⟨hz, ?_, ?_⟩
    · rw [← hplus]
      exact lt_of_le_of_lt (lintegral_mono (fun ω => binWeight_le (T ω))) hi
    · rw [← hminus]
      apply lt_of_le_of_lt (lintegral_mono (fun ω => binWeight_le (-T ω)))
      simpa [abs_neg, invResponse] using hi

theorem mape_le_inverse (m t : ℝ) (ht : t ≠ 0) :
    lMAPE m t ≤ ENNReal.ofReal |m| * invResponse t + 1 := by
  rw [lMAPE, if_neg ht]
  have hbound : |m - t| / |t| ≤ |m| * (1 / |t|) + 1 := by
    apply (div_le_iff₀ (abs_pos.mpr ht)).mpr
    have := abs_sub m t
    field_simp
    nlinarith [abs_pos.mpr ht]
  calc
    _ ≤ ENNReal.ofReal (|m| * (1 / |t|) + 1) := ENNReal.ofReal_le_ofReal hbound
    _ = _ := by rw [ENNReal.ofReal_add (by positivity) (by norm_num),
      ENNReal.ofReal_mul (abs_nonneg _)]; simp [invResponse]

theorem inverse_le_mape (m t : ℝ) (hm : m ≠ 0) (ht : t ≠ 0) :
    invResponse t ≤ (ENNReal.ofReal |m|)⁻¹ * (lMAPE m t + 1) := by
  have hbound : 1 / |t| ≤ (1 / |m|) * (|m - t| / |t| + 1) := by
    have htri : |m| ≤ |m - t| + |t| := by
      simpa using abs_add_le (m - t) t
    calc
      _ = |m| / (|m| * |t|) := by field_simp
      _ ≤ (|m - t| + |t|) / (|m| * |t|) :=
        div_le_div_of_nonneg_right htri (by positivity)
      _ = _ := by field_simp
  rw [lMAPE, if_neg ht]
  calc
    _ ≤ ENNReal.ofReal ((1 / |m|) * (|m - t| / |t| + 1)) := ENNReal.ofReal_le_ofReal hbound
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num),
        ENNReal.ofReal_div_of_pos (abs_pos.mpr hm)]
      simp

theorem measurable_mape (m : ℝ) : Measurable (lMAPE m) := by
  unfold lMAPE
  apply Measurable.ite (measurableSet_singleton 0)
  · exact measurable_const
  · exact ((measurable_const.sub measurable_id).abs.div measurable_id.abs).ennreal_ofReal

theorem J_finite_of_condition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : Ω → ℝ) (hT : Measurable T)
    (h : prop1Cond μ T) (m : ℝ) : J_ennreal μ T m < ⊤ := by
  obtain ⟨hz, hi⟩ := (prop1Cond_iff_inverse μ T hT).mp h
  have hae : ∀ᵐ ω ∂μ, T ω ≠ 0 := by simpa only [ae_iff, not_not] using hz
  have hmi : Measurable (fun ω => invResponse (T ω)) := measurable_invResponse.comp hT
  have hmm : Measurable (fun ω => ENNReal.ofReal |m| * invResponse (T ω)) := measurable_const.mul hmi
  apply lt_of_le_of_lt (lintegral_mono_ae (hae.mono (fun ω hω => mape_le_inverse m (T ω) hω)))
  rw [lintegral_add_left hmm, lintegral_const_mul _ hmi]
  simp only [lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi, (by norm_num)⟩

theorem condition_of_J_finite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : Ω → ℝ) (hT : Measurable T)
    (m : ℝ) (hm : m ≠ 0) (h : J_ennreal μ T m < ⊤) : prop1Cond μ T := by
  have haf := ae_lt_top ((measurable_mape m).comp hT) h.ne
  have hae : ∀ᵐ ω ∂μ, T ω ≠ 0 := haf.mono (by
    intro ω hω hz
    simpa [lMAPE, hz, hm] using hω)
  apply (prop1Cond_iff_inverse μ T hT).mpr
  refine ⟨by simpa only [ae_iff, not_not] using hae, ?_⟩
  have hml : Measurable (fun ω => lMAPE m (T ω)) := (measurable_mape m).comp hT
  have hma : Measurable (fun ω => lMAPE m (T ω) + 1) := hml.add measurable_const
  apply lt_of_le_of_lt (lintegral_mono_ae (hae.mono
    (fun ω hω => inverse_le_mape m (T ω) hm hω)))
  rw [lintegral_const_mul _ hma, lintegral_add_left hml]
  exact ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (abs_pos.mpr hm)))
    (by simpa only [lintegral_const, measure_univ, mul_one, J_ennreal] using
      ENNReal.add_lt_top.mpr (show J_ennreal μ T m < ⊤ ∧ (1 : ENNReal) < ⊤ from ⟨h, by norm_num⟩))

theorem prove_claim_1 : claim_1 := by
  intro Ω _ μ _ T hT
  constructor
  · exact ⟨fun h => condition_of_J_finite μ T hT 1 one_ne_zero (h 1),
      fun h m => J_finite_of_condition μ T hT h m⟩
  · intro hn m hm
    by_contra hfin
    exact hn (condition_of_J_finite μ T hT m hm (lt_top_iff_ne_top.mpr hfin))

theorem real_mape_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : Ω → ℝ) (hT : Measurable T)
    (h : prop1Cond μ T) (m : ℝ) :
    Integrable (fun ω => |m - T ω| / |T ω|) μ ∧
    (∫ ω, |m - T ω| / |T ω| ∂μ) = (J_ennreal μ T m).toReal := by
  have hf := J_finite_of_condition μ T hT h m
  have hm : AEMeasurable (fun ω => lMAPE m (T ω)) μ :=
    ((measurable_mape m).comp hT).aemeasurable
  have hae : ∀ᵐ ω ∂μ, T ω ≠ 0 := by simpa only [ae_iff, not_not] using h.1
  have heq : (fun ω => (lMAPE m (T ω)).toReal) =ᵐ[μ]
      (fun ω => |m - T ω| / |T ω|) := hae.mono (by
    intro ω hω
    simp [lMAPE, hω, ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) (abs_nonneg _))])
  exact ⟨(integrable_toReal_of_lintegral_ne_top hm hf.ne).congr heq,
    (integral_congr_ae heq).symm.trans (integral_toReal hm (ae_lt_top' hm hf.ne))⟩

theorem real_loss_convex (t x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    |a * x + b * y - t| / |t| ≤ a * (|x - t| / |t|) + b * (|y - t| / |t|) := by
  calc
    _ = |a * (x - t) + b * (y - t)| / |t| := by
      congr 2
      nlinarith [congrArg (fun r : ℝ => r * t) hab]
    _ ≤ (|a * (x - t)| + |b * (y - t)|) / |t| :=
      div_le_div_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring

theorem prove_claim_2 : claim_2 := by
  intro Ω _ μ _ T hT h
  let J : ℝ → ℝ := fun m => (J_ennreal μ T m).toReal
  have hf := real_mape_integral μ T hT h
  have hcv : ConvexOn ℝ Set.univ J := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    change J (a * x + b * y) ≤ a * J x + b * J y
    dsimp only [J]
    rw [← (hf (a * x + b * y)).2, ← (hf x).2, ← (hf y).2,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hf x).1.const_mul a) ((hf y).1.const_mul b)]
    exact integral_mono (hf _).1 (((hf x).1.const_mul a).add ((hf y).1.const_mul b))
      (fun ω => real_loss_convex (T ω) x y a b ha hb hab)
  refine ⟨hcv, ?_⟩
  have hae : ∀ᵐ ω ∂μ, T ω ≠ 0 := by simpa only [ae_iff, not_not] using h.1
  have hi := ((prop1Cond_iff_inverse μ T hT).mp h).2
  have hwi : Integrable (fun ω => 1 / |T ω|) μ := by
    have heq : (fun ω => (invResponse (T ω)).toReal) = (fun ω => 1 / |T ω|) := by
      funext ω
      exact ENNReal.toReal_ofReal (by positivity)
    rw [← heq]
    exact integrable_toReal_of_lintegral_ne_top
      (measurable_invResponse.comp hT).aemeasurable hi.ne
  let c : ℝ := ∫ ω, 1 / |T ω| ∂μ
  have hc : 0 < c := by
    have hnonneg : 0 ≤ᵐ[μ] (fun ω => 1 / |T ω|) := .of_forall (fun ω => by positivity)
    have hc₀ : 0 ≤ c := integral_nonneg_of_ae hnonneg
    by_contra hcn
    have heq := (integral_eq_zero_iff_of_nonneg_ae hnonneg hwi).mp
      (le_antisymm (le_of_not_gt hcn) hc₀)
    have hh : ∀ᵐ ω ∂μ, False := (hae.and heq).mono (by
      intro ω ⟨hω, he⟩
      have hp : 0 < 1 / |T ω| := one_div_pos.mpr (abs_pos.mpr hω)
      simpa [he] using hp)
    obtain ⟨ω, hω⟩ := Filter.Eventually.exists hh
    exact hω
  have hlow : ∀ m : ℝ, |m| * c - 1 ≤ J m := by
    intro m
    have hm : Integrable (fun ω => |m| * (1 / |T ω|) - 1) μ :=
      (hwi.const_mul _).sub (integrable_const _)
    have hle : (fun ω => |m| * (1 / |T ω|) - 1) ≤ᵐ[μ]
        (fun ω => |m - T ω| / |T ω|) := hae.mono (by
      intro ω hω
      apply (le_div_iff₀ (abs_pos.mpr hω)).mpr
      have htri : |m| ≤ |m - T ω| + |T ω| := by simpa using abs_add_le (m - T ω) (T ω)
      field_simp
      nlinarith [abs_pos.mpr hω])
    have hh := integral_mono_ae hm (hf m).1 hle
    rw [integral_sub (hwi.const_mul _) (integrable_const _), integral_const_mul,
      integral_const] at hh
    simpa [Measure.real, c, J, (hf m).2] using hh
  have hJ₀ : 0 ≤ J 0 := ENNReal.toReal_nonneg
  let R : ℝ := (J 0 + 1) / c
  have hR : 0 ≤ R := div_nonneg (by linarith) hc.le
  have hRc : R * c = J 0 + 1 := div_mul_cancel₀ _ hc.ne'
  have hcont : ContinuousOn J (Set.Icc (-R) R) :=
    (ConvexOn.continuousOn isOpen_univ hcv).mono (Set.subset_univ _)
  obtain ⟨m₀, hm₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (-R) R).Nonempty from ⟨0, by constructor <;> linarith⟩) hcont
  refine ⟨m₀, fun m => ?_⟩
  by_cases hm : m ∈ Set.Icc (-R) R
  · exact hmin hm
  · have hmR : R ≤ |m| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hm
      rcases hm with hm | hm
      · linarith [neg_le_abs m]
      · exact hm.le.trans (le_abs_self m)
    have hh := mul_le_mul_of_nonneg_right hmR hc.le
    have hh₀ := hmin (show (0 : ℝ) ∈ Set.Icc (-R) R by constructor <;> linarith)
    change J m₀ ≤ J 0 at hh₀
    have hh₁ := hlow m
    change J m₀ ≤ J m
    nlinarith

end Audit.A3847
