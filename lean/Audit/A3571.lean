import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3571

/-!
  Formalisation of Bun & Steinke, Concentrated Differential Privacy (arXiv:1603.01887).

  Two frameworks are used, each matching the paper's own setting:

  * `SubG X mu tau` is Definition 2.5: the moment generating function of `X` is bounded
    by `exp (lam^2 * tau^2 / 2)`.  It is spelled via Mathlib's `HasSubgaussianMGF` with
    constant `tau^2`, so all Mathlib sub-Gaussian lemmas apply.

  * `IsProb`, `KLd`, `Lossd` are the paper's finite (discrete) setting: a distribution is
    a probability weight function on a finite type, and the KL divergence is the sum
    `sum_x p x * log (p x / q x)`, matching Definition 2.1 together with the remark in
    Definition 3.1 that the privacy loss is defined for discrete variables.
-/

/-- Definition 2.5: `X` is `tau`-sub-Gaussian on the probability space `mu`. -/
def SubG {Ω : Type} [mΩ : MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω) (τ : ℝ) : Prop :=
  ProbabilityTheory.HasSubgaussianMGF X (‖τ‖₊ ^ 2) μ

theorem subG_nnreal (τ : ℝ) : ((‖τ‖₊ ^ 2) : NNReal) = ⟨τ ^ 2, sq_nonneg τ⟩ := by
  apply NNReal.coe_injective
  push_cast
  rw [Real.norm_eq_abs, sq_abs]
  exact (NNReal.coe_mk (τ ^ 2) (sq_nonneg τ)).symm

theorem subG_of_c {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {X : Ω → ℝ} {c : NNReal} {τ : ℝ} (h : ProbabilityTheory.HasSubgaussianMGF X c μ)
    (hc : (c : ℝ) = τ ^ 2) : SubG X μ τ := by
  have h' : c = ‖τ‖₊ ^ 2 := by
    apply NNReal.coe_injective
    push_cast
    rw [Real.norm_eq_abs, sq_abs]
    exact hc
  rw [h'] at h
  exact h

/-- A probability weight function on a finite type (the paper's discrete setting). -/
def IsProb {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Definition 2.1, discrete form: `sum_x p x * log (p x / q x)`. -/
noncomputable def KLd {α : Type} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, p a * Real.log (p a / q a)

/-- Maximal divergence bound, pointwise form on a finite type. -/
def MaxDivd {α : Type} (p q : α → ℝ) (ε : ℝ) : Prop :=
  ∀ a, p a ≤ Real.exp ε * q a

/-- Definition 3.12: maximally divergent distributions. -/
def MDd {α : Type} (p q : α → ℝ) (ε : ℝ) : Prop :=
  ∀ a, Real.log (p a / q a) = -ε ∨ Real.log (p a / q a) = 0 ∨ Real.log (p a / q a) = ε

/-! ### Lemma 2.6 (Subgaussian Concentration) -/

def claim_1 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (X : Ω → ℝ) (τ t : ℝ),
    0 < τ → SubG X μ τ → 0 ≤ t →
      μ.real {ω | t * τ ≤ X ω} ≤ Real.exp (-(t ^ 2) / 2) ∧
        μ.real {ω | X ω ≤ -(t * τ)} ≤ Real.exp (-(t ^ 2) / 2)

theorem tail_up {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {X : Ω → ℝ} {τ t : ℝ} (hτ : 0 < τ) (hX : SubG X μ τ) (ht : 0 ≤ t) :
    μ.real {ω | t * τ ≤ X ω} ≤ Real.exp (-(t ^ 2) / 2) := by
  have h := ProbabilityTheory.HasSubgaussianMGF.measure_ge_le hX (ε := t * τ) (by positivity)
  have hco : (↑(‖τ‖₊ ^ 2) : ℝ) = τ ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, sq_abs]
  have harg : -(t * τ) ^ 2 / (2 * ↑(‖τ‖₊ ^ 2)) = -(t ^ 2) / 2 := by
    rw [hco]
    have hτ' : τ ≠ 0 := ne_of_gt hτ
    field_simp
  refine h.trans (le_of_eq ?_)
  rw [harg]

theorem prove_claim_1 : claim_1 := by
  intro Ω _ μ X τ t hτ hX ht
  refine ⟨tail_up hτ hX ht, ?_⟩
  have h2 := tail_up hτ (ProbabilityTheory.HasSubgaussianMGF.neg hX) (t := t) ht
  have hset : {ω : Ω | X ω ≤ -(t * τ)} = {ω : Ω | t * τ ≤ -X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact h2

/-! ### Lemma 2.9 (Sum of Subgaussians) -/

def claim_2 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsZeroOrProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (cY : ℕ → NNReal)
    (𝔽 : MeasureTheory.Filtration ℕ mΩ) (n : ℕ),
    MeasureTheory.StronglyAdapted 𝔽 Y →
    ProbabilityTheory.HasSubgaussianMGF (Y 0) (cY 0) μ →
    (∀ i, i < n - 1 →
      ProbabilityTheory.HasCondSubgaussianMGF (𝔽 i) (𝔽.le i) (Y (i + 1)) (cY (i + 1)) (μ := μ)) →
    ProbabilityTheory.HasSubgaussianMGF (fun ω => ∑ i ∈ Finset.range n, Y i ω)
      (∑ i ∈ Finset.range n, cY i) μ

theorem prove_claim_2 : claim_2 := by
  intro Ω mΩ _ μ _ Y cY 𝔽 n hadapt h0 hcond
  exact ProbabilityTheory.HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF (Y := Y)
    (cY := cY) (ℱ := 𝔽) hadapt h0 n hcond

/-! ### Lemma 2.10 (expectation against an exponential)  --  printed form is false -/

def claim_3 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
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

/-! ### Corollary 3.4 (Concentrated Privacy Loss) -/

def claim_4 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (D : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure D] (L : Ω → ℝ) (μ τ t : ℝ),
    0 < τ → MeasureTheory.Integrable L D → (∫ ω, L ω ∂D) ≤ μ →
    SubG (fun ω => L ω - ∫ ω', L ω' ∂D) D τ → 0 ≤ t →
    D.real {ω | μ + t * τ ≤ L ω} ≤ Real.exp (-(t ^ 2) / 2)

theorem prove_claim_4 : claim_4 := by
  intro Ω _ D _ L μ τ t hτ hL hmean hsub ht
  have hset : {ω | μ + t * τ ≤ L ω} ⊆ {ω | t * τ ≤ L ω - ∫ ω', L ω' ∂D} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  have hmono := MeasureTheory.measureReal_mono hset (MeasureTheory.measure_ne_top D _)
  refine hmono.trans ?_
  exact tail_up hτ hsub ht

/-! ### Lemma 3.9 (Hoeffding's Lemma) -/

def claim_5 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (X : Ω → ℝ) (a b : ℝ),
    AEMeasurable X μ → (∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) → (∫ ω, X ω ∂μ = 0) →
    SubG X μ ((b - a) / 2)

theorem prove_claim_5 : claim_5 := by
  intro Ω _ μ _ X a b hmeas hmem hint
  have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (a := a) (b := b) hmeas hmem hint
  have hc : ((‖(b - a) / 2‖₊ ^ 2) : NNReal) = (‖b - a‖₊ / 2) ^ 2 := by
    simp
  show ProbabilityTheory.HasSubgaussianMGF X (‖(b - a) / 2‖₊ ^ 2) μ
  rw [hc]
  exact h

/-! ### Lemma 3.10 (Dwork-Rothblum-Vadhan bound) -/

def claim_6 : Prop :=
  ∀ (α : Type) [Fintype α] (p q : α → ℝ) (ε : ℝ),
    0 ≤ ε → IsProb p → IsProb q → (∀ a, 0 < q a) → (∀ a, 0 < p a) →
    MaxDivd p q ε → MaxDivd q p ε →
    KLd p q ≤ KLd p q + KLd q p ∧ KLd p q + KLd q p ≤ ε * (Real.exp ε - 1)

/-! ### Lemma 3.11 (KL tight for max-divergent pairs) -/

def claim_7 : Prop :=
  ∀ (α : Type) [Fintype α] (p q : α → ℝ) (ε : ℝ),
    0 ≤ ε → IsProb p → IsProb q → (∀ a, 0 < q a) → (∀ a, 0 < p a) →
    MaxDivd p q ε → MaxDivd q p ε →
    KLd p q ≤ ε * (Real.exp ε - 1) / 2

/-! ### Lemma 3.13 (max-divergent reduction) -/

def claim_8 : Prop :=
  ∀ (α : Type) [Fintype α] (p q : α → ℝ) (ε : ℝ),
    0 < ε → IsProb p → IsProb q → (∀ a, 0 < q a) → (∀ a, 0 < p a) →
    MaxDivd p q ε → (∀ a, q a ≤ Real.exp ε * p a) →
    ∃ (M M' : α × Bool → ℝ), IsProb M ∧ IsProb M' ∧ MDd M M' ε ∧ KLd p q ≤ KLd M M'

/-! ### Lemma 3.14 (KL divergence of max-divergent pairs is symmetric) -/

def claim_9 : Prop :=
  ∀ (α : Type) [Fintype α] (M M' : α → ℝ) (ε : ℝ),
    IsProb M → IsProb M' → (∀ a, 0 < M' a) → MDd M M' ε →
    KLd M M' = KLd M' M

/-! ### Claim 3.16 (Case I of Proposition 3.15) -/

def claim_10 : Prop :=
  ∀ (ε α : ℝ), 0 ≤ ε → α ∈ Set.Icc 0 1 →
    α * (-1 + Real.exp (-ε)) ≥ Real.exp (-(α * ε)) - 1

theorem prove_claim_10 : claim_10 := by
  intro ε α hε hα
  obtain ⟨hα0, hα1⟩ := hα
  have hs : (-1:ℝ) ≤ Real.exp (-ε) - 1 := by
    have hp := Real.exp_pos (-ε)
    linarith
  have hbern := rpow_one_add_le_one_add_mul_self (s := Real.exp (-ε) - 1) hs hα0 hα1
  rw [show (1:ℝ) + (Real.exp (-ε) - 1) = Real.exp (-ε) by ring] at hbern
  rw [← Real.exp_mul] at hbern
  have harg : -ε * α = -(α * ε) := by ring
  rw [harg] at hbern
  linarith

/-! ### Claim 3.17 (Case II of Proposition 3.15) -/

def claim_11 : Prop :=
  ∀ (ε α : ℝ), 0 ≤ ε → α ∈ Set.Icc (-1) 0 →
    α * (-1 + Real.exp ε) ≤ 1 - Real.exp (-(α * ε))

theorem prove_claim_11 : claim_11 := by
  intro ε α hε hα
  obtain ⟨hα0, hα1⟩ := hα
  have hs : (-1:ℝ) ≤ Real.exp ε - 1 := by
    have hp := Real.exp_pos ε
    linarith
  have hbern := rpow_one_add_le_one_add_mul_self (s := Real.exp ε - 1) hs
    (by linarith : (0:ℝ) ≤ -α) (by linarith : -α ≤ 1)
  rw [show (1:ℝ) + (Real.exp ε - 1) = Real.exp ε by ring] at hbern
  rw [← Real.exp_mul] at hbern
  have harg : ε * -α = -(α * ε) := by ring
  rw [harg] at hbern
  linarith

/-! ### Fact 4.6: (a+b)^k <= 2^(k-1) * (a^k + b^k) for real k >= 1 -/

def claim_12 : Prop :=
  ∀ (k a b : ℝ), 1 ≤ k → 0 ≤ a → 0 ≤ b →
    (a + b) ^ k ≤ 2 ^ (k - 1) * (a ^ k + b ^ k)

theorem prove_claim_12 : claim_12 := by
  intro k a b hk ha hb
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hk
  exact h

/-! ### Refutation of the printed Lemma 2.10 -/

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have hsg : SubG (fun _ : Unit => (0:ℝ)) (MeasureTheory.Measure.dirac ()) (1/3) := by
    have h9 := prove_claim_5 Unit (MeasureTheory.Measure.dirac ()) (fun _ => (0:ℝ))
      (-1/3) (1/3) aemeasurable_const
      (Filter.Eventually.of_forall (fun _ => by
        simp only [Set.mem_Icc]
        constructor <;> norm_num))
      (by simp)
    have hτ : (1/3 : ℝ) = (1/3 - -1/3) / 2 := by norm_num
    rw [hτ]
    exact h9
  have hc := h Unit (MeasureTheory.Measure.dirac ()) (fun _ => (-1:ℝ)) (fun _ => (0:ℝ)) (1/3)
    (MeasureTheory.integrable_const (-1))
    (by simp)
    (by simp)
    (by norm_num) (by norm_num) hsg
  have hsecond := hc.2
  have hv : (ProbabilityTheory.evariance (fun _ : Unit => (-1:ℝ))
      (MeasureTheory.Measure.dirac ())).toReal = 0 := by
    have hzero : ProbabilityTheory.evariance (fun _ : Unit => (-1:ℝ))
        (MeasureTheory.Measure.dirac ()) = 0 := by
      simp [ProbabilityTheory.evariance]
    rw [hzero]
    simp
  simp only [ProbabilityTheory.variance] at hsecond
  rw [hv] at hsecond
  norm_num at hsecond

end Audit.A3571
