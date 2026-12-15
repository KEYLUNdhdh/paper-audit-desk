import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4055

open MeasureTheory ProbabilityTheory
open scoped BigOperators

abbrev AuditE (n : ℕ) := EuclideanSpace ℝ (Fin n)

def SmoothObjective {n : ℕ} (f : AuditE n → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ Differentiable ℝ f ∧ BddBelow (Set.range f) ∧
    ∀ x y, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖

noncomputable def optimum {n : ℕ} (f : AuditE n → ℝ) : ℝ := sInf (Set.range f)

noncomputable def initialRadius {n : ℕ} (f : AuditE n → ℝ) (L : ℝ)
    (x₀ : AuditE n) : ℝ := Real.sqrt (2 * (f x₀ - optimum f) / L)

lemma initialRadius_sq {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (h : SmoothObjective f L) (x₀ : AuditE n) :
    initialRadius f L x₀ ^ 2 = 2 * (f x₀ - optimum f) / L := by
  apply Real.sq_sqrt
  exact div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (csInf_le h.2.2.1 (Set.mem_range_self x₀)))) h.1.le


def firstWeight {N : ℕ} (L : ℝ) (γ : Fin N → ℝ) (k : Fin N) : ℝ :=
  2 * γ k - L * γ k ^ 2


lemma firstWeight_positive {N : ℕ} {L : ℝ} {γ : Fin N → ℝ}
    (hL : 0 < L) (hγ : ∀ k, 0 < γ k ∧ γ k < 2 / L) (k : Fin N) :
    0 < firstWeight L γ k := by
  have hu : γ k * L < 2 := (lt_div_iff₀ hL).mp (hγ k).2
  have hp := mul_pos (hγ k).1 (sub_pos.mpr hu)
  dsimp [firstWeight]
  nlinarith



lemma first_call_budget {S N : ℕ} (R : Fin S → Fin N) (T : ℕ) :
    (∑ s, ((R s).val + 1 + T)) ≤ S * (N + T) := by
  calc
    (∑ s, ((R s).val + 1 + T)) ≤ ∑ _ : Fin S, (N + T) := by
      apply Finset.sum_le_sum
      intro s _
      exact Nat.add_le_add_right (Nat.succ_le_of_lt (R s).isLt) T
    _ = S * (N + T) := by simp

noncomputable def firstStep (L σ D : ℝ) (N : ℕ) : ℝ :=
  min (1 / L) (D / (σ * Real.sqrt N))


noncomputable def firstBound (L σ D d : ℝ) (N : ℕ) : ℝ :=
  L * d ^ 2 / N + (D + d ^ 2 / D) * σ / Real.sqrt N


structure AuditRun (n N : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) (x₀ : AuditE n) (γ w : Fin N → ℝ) where
  X : ℕ → Ω → AuditE n
  H : Fin N → Ω → AuditE n
  history : ℕ → MeasurableSpace Ω
  increasing : Monotone history
  subordinate : ∀ k, history k ≤ ‹MeasurableSpace Ω›
  adapted : ∀ k, StronglyMeasurable[history k] (X k)
  start : ∀ ω, X 0 ω = x₀
  update : ∀ k : Fin N, ∀ ω, X (k.val + 1) ω = X k.val ω - γ k • H k ω
  sampleMeasurable : ∀ k : Fin N, StronglyMeasurable[history (k.val + 1)] (H k)
  R : Ω → Fin N
  measurableR : Measurable R
  independentR : IndepFun R (fun ω => fun k : Fin (N + 1) => X k.val ω) μ
  distributionR : ∀ k, μ {ω | R ω = k} = ENNReal.ofReal (w k / ∑ j, w j)

noncomputable def runOutput {n N : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {x₀ : AuditE n} {γ w : Fin N → ℝ}
    (r : AuditRun n N Ω μ x₀ γ w) (ω : Ω) : AuditE n := r.X (r.R ω).val ω

def RunIntegrable {n N : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : AuditE n → ℝ) {x₀ : AuditE n} {γ w : Fin N → ℝ}
    (r : AuditRun n N Ω μ x₀ γ w) : Prop :=
  (∀ k ≤ N, MemLp (r.X k) 2 μ ∧ MemLp (fun ω => gradient f (r.X k ω)) 2 μ ∧
    Integrable (fun ω => f (r.X k ω)) μ) ∧
  Integrable (fun ω => ‖gradient f (runOutput r ω)‖ ^ 2) μ ∧
  Integrable (fun ω => f (runOutput r ω) - optimum f) μ

def OracleA1 {n K : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : AuditE n → ℝ) (σ : ℝ)
    (history : ℕ → MeasurableSpace Ω) (X H : Fin K → Ω → AuditE n) : Prop :=
  ∀ k, MemLp (fun ω => H k ω - gradient f (X k ω)) 2 μ ∧
    μ[fun ω => H k ω - gradient f (X k ω) | history k.val] =ᵐ[μ] 0 ∧
    (∫ ω, ‖H k ω - gradient f (X k ω)‖ ^ 2 ∂μ) ≤ σ ^ 2

def FirstOracle {n K : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : AuditE n → ℝ) (σ : ℝ)
    (history : ℕ → MeasurableSpace Ω) (X H : Fin K → Ω → AuditE n) : Prop :=
  ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (G : AuditE n → Ξ → AuditE n)
    (ξ : Fin K → Ω → Ξ),
    (∀ k, @Measurable Ω Ξ (history (k.val + 1)) _ (ξ k)) ∧
    (∀ k ω, H k ω = G (X k ω) (ξ k ω)) ∧ OracleA1 μ f σ history X H

def LightTail {n K : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : AuditE n → ℝ) (σ : ℝ)
    (history : ℕ → MeasurableSpace Ω) (X H : Fin K → Ω → AuditE n) : Prop :=
  ∀ k, Integrable (fun ω => Real.exp (‖H k ω - gradient f (X k ω)‖ ^ 2 / σ ^ 2)) μ ∧
    μ[fun ω => Real.exp (‖H k ω - gradient f (X k ω)‖ ^ 2 / σ ^ 2) |
      history k.val] ≤ᵐ[μ] fun _ => Real.exp 1


def FirstRSG : Prop :=
  ∀ (n N : ℕ), 0 < n → 0 < N →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : AuditE n → ℝ) (L σ : ℝ) (x₀ : AuditE n) (γ : Fin N → ℝ),
    SmoothObjective f L → 0 ≤ σ → (∀ k, 0 < γ k ∧ γ k < 2 / L) →
    ∀ r : AuditRun n N Ω μ x₀ γ (firstWeight L γ),
    RunIntegrable μ f r → FirstOracle μ f σ r.history (fun k => r.X k.val) r.H →
    (1 / L) * (∫ ω, ‖gradient f (runOutput r ω)‖ ^ 2 ∂μ) ≤
      (initialRadius f L x₀ ^ 2 + σ ^ 2 * ∑ k, γ k ^ 2) / ∑ k, firstWeight L γ k ∧
    (ConvexOn ℝ Set.univ f → ∀ xstar, IsMinOn f Set.univ xstar →
      (∫ ω, f (runOutput r ω) - optimum f ∂μ) ≤
        (‖x₀ - xstar‖ ^ 2 + σ ^ 2 * ∑ k, γ k ^ 2) / ∑ k, firstWeight L γ k)

def ConstantFirstRSG : Prop :=
  ∀ (n N : ℕ), 0 < n → 0 < N →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : AuditE n → ℝ) (L σ D : ℝ) (x₀ : AuditE n),
    SmoothObjective f L → 0 < σ → 0 < D →
    ∀ r : AuditRun n N Ω μ x₀ (fun _ => firstStep L σ D N)
      (firstWeight L (fun _ => firstStep L σ D N)),
    RunIntegrable μ f r → FirstOracle μ f σ r.history (fun k => r.X k.val) r.H →
    (1 / L) * (∫ ω, ‖gradient f (runOutput r ω)‖ ^ 2 ∂μ) ≤
      firstBound L σ D (initialRadius f L x₀) N ∧
    (ConvexOn ℝ Set.univ f → ∀ xstar, IsMinOn f Set.univ xstar →
      (∫ ω, f (runOutput r ω) - optimum f ∂μ) ≤ firstBound L σ D ‖x₀-xstar‖ N)


structure AuditPost (n S T : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (candidate : Fin S → Ω → AuditE n) where
  H : Fin S → Fin T → Ω → AuditE n
  history : ℕ → MeasurableSpace Ω
  increasing : Monotone history
  subordinate : ∀ k, history k ≤ ‹MeasurableSpace Ω›
  knownCandidate : ∀ s k, StronglyMeasurable[history k] (candidate s)
  adaptedSamples : ∀ s k, StronglyMeasurable[history (k.val + 1)] (H s k)
  selected : Ω → Fin S
  measurableSelected : Measurable selected
  minimizes : ∀ ω s, ‖(1 / (T : ℝ)) • ∑ k, H (selected ω) k ω‖ ≤
    ‖(1 / (T : ℝ)) • ∑ k, H s k ω‖

def success {n S T : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : AuditE n → ℝ) {c : Fin S → Ω → AuditE n} (p : AuditPost n S T Ω c)
    (ε Λ : ℝ) : Prop :=
  1 - Λ ≤ (μ {ω | ‖gradient f (c (p.selected ω) ω)‖ ^ 2 ≤ ε}).toReal

noncomputable def runCount (Λ : ℝ) : ℕ := ⌈Real.log (2 / Λ) / Real.log 2⌉₊

noncomputable def firstIterations (L σ D d ε : ℝ) : ℕ :=
  ⌈max (32 * L ^ 2 * d ^ 2 / ε) ((32 * L * (D + d ^ 2 / D) * σ / ε) ^ 2)⌉₊


lemma firstStep_bounds {L σ D : ℝ} {N : ℕ}
    (hL : 0 < L) (hσ : 0 < σ) (hD : 0 < D) (hN : 0 < N) :
    0 < firstStep L σ D N ∧ firstStep L σ D N ≤ 1 / L ∧
      firstStep L σ D N < 2 / L := by
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
  have hp : 0 < firstStep L σ D N :=
    lt_min (div_pos zero_lt_one hL) (div_pos hD (mul_pos hσ hs))
  have hu : firstStep L σ D N ≤ 1 / L := min_le_left _ _
  exact ⟨hp, hu, hu.trans_lt (by apply (div_lt_div_iff_of_pos_right hL).2; norm_num)⟩

lemma constant_first_rate {L σ D d : ℝ} {N : ℕ}
    (hL : 0 < L) (hσ : 0 < σ) (hD : 0 < D) (hN : 0 < N) :
    (d ^ 2 + σ ^ 2 * ∑ _ : Fin N, firstStep L σ D N ^ 2) /
      (∑ k : Fin N, firstWeight L (fun _ => firstStep L σ D N) k) ≤
        firstBound L σ D d N := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hn
  have hs2 := Real.sq_sqrt hn.le
  have hb := firstStep_bounds hL hσ hD hN
  have hw : 0 < 2 * firstStep L σ D N - L * firstStep L σ D N ^ 2 :=
    firstWeight_positive hL (fun _ : Fin N => ⟨hb.1, hb.2.2⟩) ⟨0, hN⟩
  simp only [firstWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hden : firstStep L σ D N ≤
      2 * firstStep L σ D N - L * firstStep L σ D N ^ 2 := by
    have hmul := (le_div_iff₀ hL).1 hb.2.1
    nlinarith [mul_nonneg hb.1.le (sub_nonneg.2 hmul)]
  calc
    _ ≤ (d ^ 2 + σ ^ 2 * (N * firstStep L σ D N ^ 2)) /
        (N * firstStep L σ D N) := by
      apply div_le_div_of_nonneg_left (by positivity) (mul_pos hn hb.1)
      exact mul_le_mul_of_nonneg_left hden hn.le
    _ = d ^ 2 / (N * firstStep L σ D N) + σ ^ 2 * firstStep L σ D N := by
      field_simp
    _ ≤ firstBound L σ D d N := by
      unfold firstStep firstBound
      rcases le_total (1 / L) (D / (σ * Real.sqrt N)) with h | h
      · rw [min_eq_left h]
        have hnoise : σ ^ 2 / L ≤ D * σ / Real.sqrt N := by
          have hh := (le_div_iff₀ (mul_pos hσ hs)).1 h
          have hh' : σ * Real.sqrt N ≤ D * L := by
            calc
              _ = (1 / L * (σ * Real.sqrt N)) * L := by field_simp
              _ ≤ D * L := mul_le_mul_of_nonneg_right hh hL.le
          apply (div_le_div_iff₀ hL hs).2
          nlinarith [mul_nonneg hσ.le (sub_nonneg.2 hh')]
        have hextra : 0 ≤ d ^ 2 / D * σ / Real.sqrt N := by positivity
        have heq : d ^ 2 / ((N : ℝ) * (1 / L)) = L * d ^ 2 / N := by
          field_simp
        rw [heq, add_mul, add_div]
        have hz := hnoise.trans (le_add_of_nonneg_right hextra)
        simp only [div_eq_mul_inv, one_mul] at hz ⊢
        linarith
      · rw [min_eq_right h]
        have heq : d ^ 2 / ((N : ℝ) * (D / (σ * Real.sqrt N))) =
            d ^ 2 / D * σ / Real.sqrt N := by
          apply (div_eq_div_iff (mul_ne_zero hn.ne' (div_ne_zero hD.ne'
            (mul_ne_zero hσ.ne' hs.ne'))) hs.ne').2
          field_simp
          nlinarith
        rw [heq]
        have hextra : 0 ≤ L * d ^ 2 / N := by positivity
        have heq' : σ ^ 2 * (D / (σ * Real.sqrt N)) = D * σ / Real.sqrt N := by
          field_simp
        rw [heq', add_mul, add_div]
        linarith

theorem constantRate_of_firstRSG (hmain : FirstRSG) : ConstantFirstRSG := by
  intro n N hn hN Ω m μ hμ f L σ D x₀ hf hσ hD r hi ho
  have hb := firstStep_bounds hf.1 hσ hD hN
  have hr := hmain n N hn hN Ω μ f L σ x₀ (fun _ => firstStep L σ D N)
    hf hσ.le (fun _ => ⟨hb.1, hb.2.2⟩) r hi ho
  constructor
  · exact hr.1.trans (constant_first_rate hf.1 hσ hD hN)
  · intro hc xs hx
    exact (hr.2 hc xs hx).trans (constant_first_rate hf.1 hσ hD hN)

lemma audit_integrable_inner {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {a b : Ω → AuditE n} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun ω => inner ℝ (a ω) (b ω)) μ :=
  memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 ha hb)

lemma audit_conditional_orthogonality {n : ℕ} {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {h : MeasurableSpace Ω} (hh : h ≤ m)
    {a b : Ω → AuditE n} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hm : StronglyMeasurable[h] a) (hz : μ[b | h] =ᵐ[μ] 0) :
    (∫ ω, inner ℝ (a ω) (b ω) ∂μ) = 0 := by
  have hi := @audit_integrable_inner n Ω m μ a b ha hb
  have hp := condExp_bilin_of_stronglyMeasurable_left (mΩ := m) (μ := μ) (m := h)
    (innerSL ℝ) hm hi
    (hb.integrable (by norm_num))
  have he : μ[fun ω => inner ℝ (a ω) (b ω) | h] =ᵐ[μ] 0 := by
    filter_upwards [hp, hz] with ω hp hz
    change μ[fun ω => inner ℝ (a ω) (b ω) | h] ω =
      inner ℝ (a ω) (μ[b | h] ω) at hp
    simpa [hz] using hp
  calc
    _ = ∫ ω, μ[fun ω => inner ℝ (a ω) (b ω) | h] ω ∂μ :=
      (integral_condExp hh).symm
    _ = 0 := by rw [integral_congr_ae he]; simp


lemma audit_integral_add_sq {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {a b : Ω → AuditE n} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (ho : (∫ ω, inner ℝ (a ω) (b ω) ∂μ) = 0) :
    (∫ ω, ‖a ω + b ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖a ω‖ ^ 2 ∂μ) + ∫ ω, ‖b ω‖ ^ 2 ∂μ := by
  have ha' := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).1 ha
  have hb' := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).1 hb
  have hi := audit_integrable_inner ha hb
  simp_rw [norm_add_sq_real]
  have h1 := integral_add (ha'.add (hi.const_mul 2)) hb'
  have h2 := integral_add ha' (hi.const_mul 2)
  simp only [Pi.add_apply] at h1 h2
  rw [h1, h2, integral_const_mul, ho]
  ring

lemma audit_markov_sq {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → AuditE n} (ha : MemLp a 2 μ) {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hb : (∫ ω, ‖a ω‖ ^ 2 ∂μ) ≤ v) :
    (μ {ω | t * v ≤ ‖a ω‖ ^ 2}).toReal ≤ 1 / t := by
  have hp := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (Filter.Eventually.of_forall (fun ω => sq_nonneg ‖a ω‖))
    ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).1 ha) (t * v)
  apply (le_div_iff₀ ht).2
  have hh := hp.trans hb
  change t * v * (μ {ω | t * v ≤ ‖a ω‖ ^ 2}).toReal ≤ v at hh
  nlinarith

lemma audit_norm_add_sq_le {n : ℕ} (a b : AuditE n) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b)]

lemma audit_selection_bound {n S : ℕ} (g q : Fin S → AuditE n) (i j : Fin S)
    (hmin : ‖q i‖ ≤ ‖q j‖) {M : ℝ} (hi : ‖q i - g i‖ ^ 2 ≤ M)
    (hj : ‖q j - g j‖ ^ 2 ≤ M) :
    ‖g i‖ ^ 2 ≤ 4 * ‖g j‖ ^ 2 + 6 * M := by
  have h1 := audit_norm_add_sq_le (q i) (g i - q i)
  have h2 := audit_norm_add_sq_le (g j) (q j - g j)
  rw [add_sub_cancel] at h1 h2
  rw [norm_sub_rev] at h1
  nlinarith [norm_nonneg (q i), norm_nonneg (q j)]


lemma audit_smooth_descent {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) (x v : AuditE n) :
    f (x + v) ≤ f x + inner ℝ (gradient f x) v + L / 2 * ‖v‖ ^ 2 := by
  let q : ℝ → ℝ := fun t => f (x + t • v) -
    (f x + t * inner ℝ (gradient f x) v + L / 2 * t ^ 2 * ‖v‖ ^ 2)
  have hd : ∀ t : ℝ, HasDerivAt q
      (inner ℝ (gradient f (x + t • v)) v -
        (inner ℝ (gradient f x) v + L * t * ‖v‖ ^ 2)) t := by
    intro t
    have hp : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hc := (hf.2.1 (x + t • v)).hasFDerivAt.comp_hasDerivAt t hp
    rw [← inner_gradient_left] at hc
    have hq : HasDerivAt
        (fun t : ℝ => f x + t * inner ℝ (gradient f x) v + L / 2 * t ^ 2 * ‖v‖ ^ 2)
        (inner ℝ (gradient f x) v + L * t * ‖v‖ ^ 2) t := by
      convert (((hasDerivAt_const t (f x)).add
        ((hasDerivAt_id t).mul_const (inner ℝ (gradient f x) v))).add
        ((((hasDerivAt_id t).pow 2).const_mul (L / 2)).mul_const (‖v‖ ^ 2))) using 1 <;>
        simp only [Pi.pow_apply, id_eq]
      · funext s
        simp only [Pi.add_apply]
      · ring
    exact hc.sub hq
  have hle : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), deriv q t ≤ 0 := by
    intro t ht
    have ht0 : 0 ≤ t := (Set.mem_Ioo.1 (by simpa using ht)).1.le
    have hl := hf.2.2.2 x (x + t • v)
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hl
    have hc := real_inner_le_norm (gradient f (x + t • v) - gradient f x) v
    have hm := mul_le_mul_of_nonneg_right hl (norm_nonneg v)
    rw [(hd t).deriv]
    rw [inner_sub_left] at hc
    nlinarith
  have hres := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    hle 0 (by simp) 1 (by simp) (by norm_num)
  dsimp [q] at hres
  simpa using hres

lemma audit_convex_support {n : ℕ} {f : AuditE n → ℝ}
    (hf : Differentiable ℝ f) (hc : ConvexOn ℝ Set.univ f) (x v : AuditE n) :
    f x + inner ℝ (gradient f x) v ≤ f (x + v) := by
  have hpath := hc.comp_affineMap (AffineMap.lineMap x (x + v))
  have heq : (f ∘ AffineMap.lineMap x (x + v)) = fun t : ℝ => f (x + t • v) := by
    funext t
    change f (AffineMap.lineMap x (x + v) t) = f (x + t • v)
    apply congrArg f
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, add_comm]
  rw [heq] at hpath
  have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hd := (hf (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hp
  simp only [zero_smul, add_zero, ← inner_gradient_left] at hd
  have hs := hpath.le_slope_of_hasDerivAt (by simp) (by simp) zero_lt_one hd
  simp only [slope, vsub_eq_sub, sub_zero, zero_smul, one_smul, add_zero,
    smul_eq_mul, inv_one, one_mul] at hs
  linarith

lemma audit_gradient_gap {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) (x : AuditE n) :
    ‖gradient f x‖ ^ 2 / (2 * L) ≤ f x - optimum f := by
  have hd := audit_smooth_descent hf x ((-(1 / L)) • gradient f x)
  have hl : optimum f ≤ f (x + (-(1 / L)) • gradient f x) :=
    csInf_le hf.2.2.1 (Set.mem_range_self _)
  simp only [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, neg_sq] at hd
  have hL := hf.1
  field_simp at hd ⊢
  nlinarith

lemma audit_minimizer_gradient_zero {n : ℕ} {f : AuditE n → ℝ} {xs : AuditE n}
    (hx : IsMinOn f Set.univ xs) : gradient f xs = 0 := by
  have hm : IsLocalMin f xs := Filter.Eventually.of_forall (fun x => hx (Set.mem_univ x))
  simp [gradient, hm.fderiv_eq_zero]

lemma audit_convex_cocoercivity {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) (hc : ConvexOn ℝ Set.univ f) {xs : AuditE n}
    (hx : IsMinOn f Set.univ xs) (x : AuditE n) :
    f x - f xs + ‖gradient f x‖ ^ 2 / (2 * L) ≤
      inner ℝ (gradient f x) (x - xs) := by
  have hd := audit_smooth_descent hf xs ((1 / L) • gradient f x)
  rw [audit_minimizer_gradient_zero hx] at hd
  simp only [inner_zero_left, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hd
  have hs := audit_convex_support hf.2.1 hc x (xs + (1 / L) • gradient f x - x)
  rw [add_sub_cancel] at hs
  simp only [inner_sub_right, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq] at hs
  rw [inner_sub_right]
  have hL := hf.1
  have he : L / 2 * (1 / L) ^ 2 * ‖gradient f x‖ ^ 2 =
      ‖gradient f x‖ ^ 2 / (2 * L) := by field_simp
  rw [← mul_assoc, he] at hd
  have he' : (1 / L) * ‖gradient f x‖ ^ 2 =
      2 * (‖gradient f x‖ ^ 2 / (2 * L)) := by ring
  rw [he'] at hs
  linarith

lemma audit_minimum_optimum {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) {xs : AuditE n} (hx : IsMinOn f Set.univ xs) :
    optimum f = f xs := by
  apply le_antisymm (csInf_le hf.2.2.1 (Set.mem_range_self xs))
  apply le_csInf (Set.range_nonempty f)
  rintro y ⟨x, rfl⟩
  exact hx (Set.mem_univ x)

lemma audit_convex_gradient_inner {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) (hc : ConvexOn ℝ Set.univ f) {xs : AuditE n}
    (hx : IsMinOn f Set.univ xs) (x : AuditE n) :
    ‖gradient f x‖ ^ 2 / L ≤ inner ℝ (gradient f x) (x - xs) := by
  have h1 := audit_gradient_gap hf x
  rw [audit_minimum_optimum hf hx] at h1
  have h2 := audit_convex_cocoercivity hf hc hx x
  have he : ‖gradient f x‖ ^ 2 / L = 2 * (‖gradient f x‖ ^ 2 / (2 * L)) := by ring
  rw [he]
  linarith

lemma audit_gradient_continuous {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) : Continuous (gradient f) := by
  apply (show LipschitzWith ⟨L, hf.1.le⟩ (gradient f) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖
  exact hf.2.2.2 y x

lemma audit_runOutput_integral {n N : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x₀ : AuditE n} {γ w : Fin N → ℝ}
    (r : AuditRun n N Ω μ x₀ γ w) (hw : ∀ k, 0 < w k)
    (g : AuditE n → ℝ) (hg : Measurable g)
    (hi : ∀ k : Fin N, Integrable (fun ω => g (r.X k.val ω)) μ)
    (_hout : Integrable (fun ω => g (runOutput r ω)) μ) :
    (∫ ω, g (runOutput r ω) ∂μ) =
      ∑ k : Fin N, (w k / ∑ j, w j) * ∫ ω, g (r.X k.val ω) ∂μ := by
  classical
  let a (k : Fin N) : Fin N → ℝ := fun j => if j = k then 1 else 0
  have hm (k : Fin N) : Measurable (a k) := measurable_of_finite _
  have hid (k : Fin N) : IndepFun (fun ω => a k (r.R ω))
      (fun ω => g (r.X k.val ω)) μ := by
    exact r.independentR.comp (hm k) (hg.comp (measurable_pi_apply ⟨k.val, by omega⟩))
  have he (ω : Ω) : g (runOutput r ω) = ∑ k, a k (r.R ω) * g (r.X k.val ω) := by
    simp [a, runOutput]
  have hai (k : Fin N) : Integrable (fun ω => a k (r.R ω) * g (r.X k.val ω)) μ := by
    convert (hi k).indicator (r.measurableR (measurableSet_singleton k)) using 1
    funext ω
    simp [a, Set.indicator]
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun k _ => hai k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [(hid k).integral_fun_mul_eq_mul_integral
    ((hm k).comp r.measurableR).aestronglyMeasurable (hi k).aestronglyMeasurable]
  have ha : (∫ ω, a k (r.R ω) ∂μ) = (μ {ω | r.R ω = k}).toReal := by
    have heq : (fun ω => a k (r.R ω)) = {ω | r.R ω = k}.indicator (fun _ => (1 : ℝ)) := by
      funext ω
      simp [a, Set.indicator_apply]
    rw [heq]
    rw [integral_indicator (show MeasurableSet {ω | r.R ω = k} from measurableSet_eq_fun r.measurableR measurable_const)]
    simp [measureReal_def]
  rw [ha, r.distributionR, ENNReal.toReal_ofReal (div_nonneg (hw k).le
    (Finset.sum_nonneg (fun j _ => (hw j).le)))]

lemma audit_telescope (N : ℕ) (u : ℕ → ℝ) :
    (∑ k : Fin N, (u k.val - u (k.val + 1))) = u 0 - u N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

set_option maxHeartbeats 2000000 in
theorem prove_firstRSG : FirstRSG := by
  intro n N hn hN Ω m μ hμ f L σ x₀ γ hf hσ hγ r hi ho
  classical
  have hgc := audit_gradient_continuous hf
  have hL := hf.1
  rcases ho with ⟨Ξ, mΞ, G, ξ, hξ, hG, ho⟩
  have hw := firstWeight_positive hf.1 hγ
  have hW : 0 < ∑ k, firstWeight L γ k :=
    Finset.sum_pos (fun k _ => hw k) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let E (k : Fin N) (ω : Ω) := r.H k ω - gradient f (r.X k.val ω)
  have hg (k : ℕ) (hk : k ≤ N) := (hi.1 k hk).2.1
  have hgs (k : ℕ) : StronglyMeasurable[r.history k] (fun ω => gradient f (r.X k ω)) :=
    hgc.comp_stronglyMeasurable (r.adapted k)
  have he (k : Fin N) : MemLp (E k) 2 μ := (ho k).1
  have hH (k : Fin N) : MemLp (r.H k) 2 μ := by
    convert (hg k.val (by omega)).add (he k) using 1
    funext ω
    simp [E]
  have hs (k : ℕ) (hk : k ≤ N) : Integrable (fun ω => ‖gradient f (r.X k ω)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hg k hk).aestronglyMeasurable).1 (hg k hk)
  have hnoise (k : Fin N) : (∫ ω, inner ℝ (gradient f (r.X k.val ω)) (E k ω) ∂μ) = 0 :=
    audit_conditional_orthogonality (r.subordinate _) (hg k.val (by omega)) (he k)
      (hgs _) (ho k).2.1
  have hnorm (k : Fin N) : (∫ ω, ‖r.H k ω‖ ^ 2 ∂μ) ≤
      (∫ ω, ‖gradient f (r.X k.val ω)‖ ^ 2 ∂μ) + σ ^ 2 := by
    have hh := audit_integral_add_sq (hg k.val (by omega)) (he k) (hnoise k)
    simp only [E, add_sub_cancel] at hh
    rw [hh]
    exact add_le_add_right (ho k).2.2 _
  have hinner (k : Fin N) :
      (∫ ω, inner ℝ (gradient f (r.X k.val ω)) (r.H k ω) ∂μ) =
      ∫ ω, ‖gradient f (r.X k.val ω)‖ ^ 2 ∂μ := by
    have hp : ∀ ω, inner ℝ (gradient f (r.X k.val ω)) (r.H k ω) =
        ‖gradient f (r.X k.val ω)‖ ^ 2 + inner ℝ (gradient f (r.X k.val ω)) (E k ω) := by
      intro ω
      simp [E, inner_sub_right]
    simp_rw [hp]
    rw [integral_add (hs _ (by omega)) (audit_integrable_inner (hg _ (by omega)) (he k)), hnoise]
    simp
  have hstep (k : Fin N) : firstWeight L γ k *
      (∫ ω, ‖gradient f (r.X k.val ω)‖ ^ 2 ∂μ) ≤
      2 * ((∫ ω, f (r.X k.val ω) ∂μ) - (∫ ω, f (r.X (k.val + 1) ω) ∂μ)) +
        L * σ ^ 2 * γ k ^ 2 := by
    have hp (ω : Ω) := audit_smooth_descent hf (r.X k.val ω) (-(γ k) • r.H k ω)
    simp only [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq] at hp
    have hu (ω : Ω) : r.X k.val ω + -(γ k) • r.H k ω = r.X (k.val + 1) ω := by
      rw [r.update]; module
    simp_rw [hu, ← mul_assoc] at hp
    have hfi := (hi.1 k.val (by omega)).2.2
    have hii := (audit_integrable_inner (hg k.val (by omega)) (hH k)).const_mul (-γ k)
    have hni := ((memLp_two_iff_integrable_sq_norm (hH k).aestronglyMeasurable).1 (hH k)).const_mul (L / 2 * γ k ^ 2)
    have hh := integral_mono (hi.1 (k.val + 1) (by omega)).2.2 ((hfi.add hii).add hni) hp
    have hia := integral_add (hfi.add hii) hni
    have hib := integral_add hfi hii
    simp only [Pi.add_apply] at hh hia hib
    rw [hia, hib] at hh
    simp only [integral_const_mul] at hh
    have hb := mul_le_mul_of_nonneg_left (hnorm k) (show 0 ≤ L / 2 * γ k ^ 2 by positivity)
    rw [hinner] at hh
    dsimp [firstWeight]
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hstep k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [audit_telescope N (fun j => ∫ ω, f (r.X j ω) ∂μ)] at hsum
  have hstart : (∫ ω, f (r.X 0 ω) ∂μ) = f x₀ := by simp_rw [r.start]; simp
  rw [hstart] at hsum
  have hend : optimum f ≤ ∫ ω, f (r.X N ω) ∂μ := by
    simpa using integral_mono (integrable_const (optimum f)) (hi.1 N le_rfl).2.2
      (fun ω => csInf_le hf.2.2.1 (Set.mem_range_self _))
  have hout := audit_runOutput_integral r hw (fun x => ‖gradient f x‖ ^ 2)
    (hgc.norm.pow 2).measurable (fun k => hs _ (by omega)) hi.2.1
  constructor
  · rw [hout]
    have heq : (∑ k, (firstWeight L γ k / ∑ j, firstWeight L γ j) *
        ∫ ω, ‖gradient f (r.X k.val ω)‖ ^ 2 ∂μ) =
        (∑ k, firstWeight L γ k * ∫ ω, ‖gradient f (r.X k.val ω)‖ ^ 2 ∂μ) /
          ∑ j, firstWeight L γ j := by simp_rw [div_mul_eq_mul_div]; rw [Finset.sum_div]
    rw [heq, ← mul_div_assoc, div_le_div_iff_of_pos_right hW, initialRadius_sq hf]
    apply (mul_le_mul_iff_right₀ hf.1).mp
    field_simp [hf.1.ne']
    nlinarith
  · intro hc xs hx
    have hdist (k : ℕ) (hk : k ≤ N) : MemLp (fun ω => r.X k ω - xs) 2 μ :=
      (hi.1 k hk).1.sub (memLp_const xs)
    have hds (k : ℕ) (hk : k ≤ N) : Integrable (fun ω => ‖r.X k ω - xs‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hdist k hk).aestronglyMeasurable).1 (hdist k hk)
    have hgap (k : ℕ) (hk : k ≤ N) : Integrable (fun ω => f (r.X k ω) - optimum f) μ :=
      (hi.1 k hk).2.2.sub (integrable_const _)
    have hdstep (k : Fin N) : firstWeight L γ k *
        (∫ ω, f (r.X k.val ω) - optimum f ∂μ) ≤
        (∫ ω, ‖r.X k.val ω - xs‖ ^ 2 ∂μ) -
          (∫ ω, ‖r.X (k.val + 1) ω - xs‖ ^ 2 ∂μ) + σ ^ 2 * γ k ^ 2 := by
      have hz := audit_conditional_orthogonality (r.subordinate _) (hdist k.val (by omega))
        (he k) ((r.adapted _).sub stronglyMeasurable_const) (ho k).2.1
      have hdi := audit_integrable_inner (hdist k.val (by omega)) (he k)
      have hp (ω : Ω) : ‖r.X (k.val + 1) ω - xs‖ ^ 2 ≤
          ‖r.X k.val ω - xs‖ ^ 2 - firstWeight L γ k * (f (r.X k.val ω) - optimum f) -
            2 * γ k * inner ℝ (r.X k.val ω - xs) (E k ω) + γ k ^ 2 * ‖E k ω‖ ^ 2 +
            (2 * γ k ^ 2) * inner ℝ (gradient f (r.X k.val ω)) (E k ω) := by
        have hgi := audit_convex_gradient_inner hf hc hx (r.X k.val ω)
        have hsu := audit_convex_support hf.2.1 hc (r.X k.val ω) (xs - r.X k.val ω)
        rw [add_sub_cancel, ← audit_minimum_optimum hf hx] at hsu
        have hc1 : f (r.X k.val ω) - optimum f ≤ inner ℝ (gradient f (r.X k.val ω)) (r.X k.val ω - xs) := by
          simp only [inner_sub_right] at hsu ⊢; linarith
        have hc2 := (div_le_iff₀ hf.1).mp hgi
        have hb := mul_le_mul_of_nonneg_left hc1 (hw k).le
        have hb2 := mul_le_mul_of_nonneg_left hc2 (sq_nonneg (γ k))
        rw [r.update]
        have heq : r.X k.val ω - γ k • r.H k ω - xs =
            (r.X k.val ω - xs) - γ k • (gradient f (r.X k.val ω) + E k ω) := by dsimp [E]; module
        rw [heq, norm_sub_sq_real, inner_smul_right, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real, inner_add_right]
        rw [real_inner_comm (gradient f (r.X k.val ω)) (r.X k.val ω - xs)]
        dsimp [firstWeight] at hb ⊢
        nlinarith
      have h1 := (hds k.val (by omega)).sub ((hgap k.val (by omega)).const_mul (firstWeight L γ k))
      have h2 := hdi.const_mul (2 * γ k)
      have h3 := ((memLp_two_iff_integrable_sq_norm (he k).aestronglyMeasurable).1 (he k)).const_mul (γ k ^ 2)
      have h4 := (audit_integrable_inner (hg k.val (by omega)) (he k)).const_mul (2 * γ k ^ 2)
      have hh := integral_mono (hds (k.val + 1) (by omega)) (((h1.sub h2).add h3).add h4) hp
      have hia := integral_add ((h1.sub h2).add h3) h4
      have hib := integral_add (h1.sub h2) h3
      have hic := integral_sub h1 h2
      have hid := integral_sub (hds k.val (by omega)) ((hgap k.val (by omega)).const_mul (firstWeight L γ k))
      simp only [Pi.add_apply, Pi.sub_apply] at hh hia hib hic hid
      rw [hia, hib, hic, hid] at hh
      simp only [integral_const_mul, hz, hnoise, mul_zero, sub_zero, add_zero] at hh
      have hv := mul_le_mul_of_nonneg_left (ho k).2.2 (sq_nonneg (γ k))
      nlinarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hdstep k)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [audit_telescope N (fun j => ∫ ω, ‖r.X j ω - xs‖ ^ 2 ∂μ)] at hsum
    have hstart : (∫ ω, ‖r.X 0 ω - xs‖ ^ 2 ∂μ) = ‖x₀ - xs‖ ^ 2 := by simp_rw [r.start]; simp
    rw [hstart] at hsum
    have hend : 0 ≤ ∫ ω, ‖r.X N ω - xs‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
    rw [audit_runOutput_integral r hw (fun x => f x - optimum f)
      (hf.2.1.continuous.sub continuous_const).measurable (fun k => hgap _ (by omega)) hi.2.2]
    apply (le_div_iff₀ hW).2
    have heq : (∑ k, (firstWeight L γ k / ∑ j, firstWeight L γ j) *
        ∫ ω, f (r.X k.val ω) - optimum f ∂μ) * (∑ j, firstWeight L γ j) =
        ∑ k, firstWeight L γ k * ∫ ω, f (r.X k.val ω) - optimum f ∂μ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      field_simp
    rw [heq]
    nlinarith

lemma prove_claim_2 : ConstantFirstRSG := constantRate_of_firstRSG prove_firstRSG


lemma audit_firstBound_pos {L σ D d : ℝ} {N : ℕ}
    (hL : 0 < L) (hσ : 0 < σ) (hD : 0 < D) (hN : 0 < N) :
    0 < firstBound L σ D d N := by
  unfold firstBound
  have hd : 0 < D + d ^ 2 / D := add_pos_of_pos_of_nonneg hD (by positivity)
  exact add_pos_of_nonneg_of_pos (by positivity)
    (div_pos (mul_pos hd hσ) (Real.sqrt_pos.2 (Nat.cast_pos.2 hN)))


lemma audit_runCount_bound {Λ : ℝ} (hΛ : 0 < Λ) :
    (2 : ℝ) ^ (-(runCount Λ : ℤ)) ≤ Λ / 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : Real.log (2 / Λ) / Real.log 2 ≤ (runCount Λ : ℝ) := Nat.le_ceil _
  have hh' : Real.log (2 / Λ) ≤ (runCount Λ : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog).mp hh
  have he := Real.exp_le_exp.mpr (neg_le_neg hh')
  simp only [Real.exp_neg] at he
  have he2 : Real.exp ((runCount Λ : ℝ) * Real.log 2) = (2 : ℝ) ^ runCount Λ := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hex : Real.exp (Real.log (2 / Λ)) = 2 / Λ := Real.exp_log (div_pos (by norm_num) hΛ)
  rw [he2, hex] at he
  simpa [zpow_neg, zpow_natCast, one_div] using he

lemma audit_firstIterations_bound {L σ D d ε : ℝ} {N : ℕ}
    (hL : 0 < L) (hσ : 0 < σ) (hD : 0 < D) (hε : 0 < ε) (hN : 0 < N)
    (h : N = firstIterations L σ D d ε) : L * firstBound L σ D d N ≤ ε / 16 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hn
  have hceil : max (32 * L ^ 2 * d ^ 2 / ε)
      ((32 * L * (D + d ^ 2 / D) * σ / ε) ^ 2) ≤ (N : ℝ) := by rw [h]; exact Nat.le_ceil _
  have ha := (le_max_left _ _).trans hceil
  have hb := (le_max_right _ _).trans hceil
  have hq : 0 ≤ 32 * L * (D + d ^ 2 / D) * σ / ε := by positivity
  have hs2 := Real.sq_sqrt hn.le
  have hroot : 32 * L * (D + d ^ 2 / D) * σ / ε ≤ Real.sqrt N := by nlinarith
  have ha' := (div_le_iff₀ hε).mp ha
  have hb' := (div_le_iff₀ hε).mp hroot
  have h1 : L ^ 2 * d ^ 2 / N ≤ ε / 32 := by apply (div_le_iff₀ hn).2; nlinarith
  have h2 : L * (D + d ^ 2 / D) * σ / Real.sqrt N ≤ ε / 32 := by
    apply (div_le_iff₀ hs).2; nlinarith
  unfold firstBound
  have he : L * (L * d ^ 2 / N + (D + d ^ 2 / D) * σ / Real.sqrt N) =
      L ^ 2 * d ^ 2 / N + L * (D + d ^ 2 / D) * σ / Real.sqrt N := by ring
  rw [he]; linarith

noncomputable def lightSamplesReal (S : ℕ) (σ ε Λ : ℝ) : ℝ :=
  24 * σ ^ 2 / ε * (1 + Real.sqrt (3 * Real.log (2 * (S + 1) / Λ))) ^ 2

def claim_1 : Prop :=
  ∀ (n N S T : ℕ), 0 < n → 0 < N → 0 < S → 0 < T →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : AuditE n → ℝ) (L σ D : ℝ) (x₀ : AuditE n),
    SmoothObjective f L → 0 < σ → 0 < D →
    ∀ r : Fin S → AuditRun n N Ω μ x₀ (fun _ => firstStep L σ D N)
      (firstWeight L (fun _ => firstStep L σ D N)),
    (∀ s, RunIntegrable μ f (r s) ∧
      FirstOracle μ f σ (r s).history (fun k => (r s).X k.val) (r s).H) →
    iIndepFun (fun s ω => runOutput (r s) ω) μ →
    ∀ p : AuditPost n S T Ω (fun s => runOutput (r s)),
    (∀ s, FirstOracle μ f σ p.history (fun _ => runOutput (r s)) (p.H s)) →
    (∀ s, LightTail μ f σ (r s).history (fun k => (r s).X k.val) (r s).H) ∧
      (∀ s, LightTail μ f σ p.history (fun _ => runOutput (r s)) (p.H s)) →
    (∀ t : ℝ, 0 < t →
      (μ {ω | 4 * (2 * L * firstBound L σ D (initialRadius f L x₀) N +
        3 * (1 + t) ^ 2 * σ ^ 2 / T) ≤
        ‖gradient f (runOutput (r (p.selected ω)) ω)‖ ^ 2}).toReal ≤
        (S + 1) * Real.exp (-t ^ 2 / 3) + (2 : ℝ) ^ (-(S : ℤ))) ∧
    (∀ ε Λ : ℝ, 0 < ε → 0 < Λ → Λ < 1 →
      S = runCount Λ → N = firstIterations L σ D (initialRadius f L x₀) ε →
      (T : ℝ) = lightSamplesReal S σ ε Λ →
      success μ f p ε Λ ∧
      ∀ ω, ((∑ s, (((r s).R ω).val + 1 + T)) : ℝ) ≤
        (S : ℝ) * ((N : ℝ) + lightSamplesReal S σ ε Λ))

lemma audit_real_call_budget {S N T : ℕ} (R : Fin S → Fin N)
    {σ ε Λ : ℝ} (hT : (T : ℝ) = lightSamplesReal S σ ε Λ) :
    ((∑ s, ((R s).val + 1 + T)) : ℝ) ≤
      (S : ℝ) * ((N : ℝ) + lightSamplesReal S σ ε Λ) := by
  have h := (Nat.cast_le (α := ℝ)).mpr (first_call_budget R T)
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hT] using h

lemma audit_lightSamplesReal_bound {S T : ℕ} {σ ε Λ : ℝ}
    (hT : 0 < T) (hε : 0 < ε)
    (h : (T : ℝ) = lightSamplesReal S σ ε Λ) :
    12 * (1 + Real.sqrt (3 * Real.log (2 * (S + 1) / Λ))) ^ 2 * σ ^ 2 / T = ε / 2 := by
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hh : ε * (T : ℝ) =
      24 * σ ^ 2 * (1 + Real.sqrt (3 * Real.log (2 * (S + 1) / Λ))) ^ 2 := by
    rw [h, lightSamplesReal]
    field_simp
  apply (div_eq_iff ht.ne').mpr
  nlinarith [hh]

lemma audit_light_log_parameter {S : ℕ} {Λ : ℝ}
    (hΛ : 0 < Λ) (hΛ1 : Λ < 1) :
    0 < Real.sqrt (3 * Real.log (2 * (S + 1) / Λ)) ∧
    (S + 1 : ℝ) * Real.exp
      (-Real.sqrt (3 * Real.log (2 * (S + 1) / Λ)) ^ 2 / 3) = Λ / 2 := by
  have hs : (0 : ℝ) < S + 1 := by positivity
  have hq : (1 : ℝ) < 2 * (S + 1) / Λ := by
    apply (lt_div_iff₀ hΛ).mpr
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    linarith
  have hl := Real.log_pos hq
  constructor
  · exact Real.sqrt_pos.mpr (by positivity)
  · rw [Real.sq_sqrt (by positivity : 0 ≤ 3 * Real.log (2 * (S + 1) / Λ))]
    have he : -(3 * Real.log (2 * (S + 1) / Λ)) / 3 =
        -Real.log (2 * (S + 1) / Λ) := by ring
    rw [he, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
lemma audit_light_part_b {n N S T : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : AuditE n → ℝ} {L σ D : ℝ}
    {x₀ : AuditE n} (hN : 0 < N) (hT : 0 < T)
    (hf : SmoothObjective f L) (hσ : 0 < σ) (hD : 0 < D)
    (r : Fin S → AuditRun n N Ω μ x₀ (fun _ => firstStep L σ D N)
      (firstWeight L (fun _ => firstStep L σ D N)))
    (p : AuditPost n S T Ω (fun s => runOutput (r s)))
    (htail : ∀ t : ℝ, 0 < t →
      (μ {ω | 4 * (2 * L * firstBound L σ D (initialRadius f L x₀) N +
        3 * (1 + t) ^ 2 * σ ^ 2 / T) ≤
        ‖gradient f (runOutput (r (p.selected ω)) ω)‖ ^ 2}).toReal ≤
        (S + 1) * Real.exp (-t ^ 2 / 3) + (2 : ℝ) ^ (-(S : ℤ)))
    (ε Λ : ℝ) (hε : 0 < ε) (hΛ : 0 < Λ) (hΛ1 : Λ < 1)
    (hSc : S = runCount Λ)
    (hNc : N = firstIterations L σ D (initialRadius f L x₀) ε)
    (hTc : (T : ℝ) = lightSamplesReal S σ ε Λ) :
    success μ f p ε Λ ∧
      ∀ ω, ((∑ s, (((r s).R ω).val + 1 + T)) : ℝ) ≤
        (S : ℝ) * ((N : ℝ) + lightSamplesReal S σ ε Λ) := by
  have hlog := audit_light_log_parameter (S := S) hΛ hΛ1
  have hh := htail _ hlog.1
  rw [hlog.2] at hh
  have hbb := audit_firstIterations_bound hf.1 hσ hD hε hN hNc
  have hss := audit_lightSamplesReal_bound hT hε hTc
  have hth : 4 * (2 * L * firstBound L σ D (initialRadius f L x₀) N +
      3 * (1 + Real.sqrt (3 * Real.log (2 * (S + 1) / Λ))) ^ 2 * σ ^ 2 / T) ≤ ε := by
    simp only [mul_div_assoc] at hss ⊢
    nlinarith
  have hcnt : (2 : ℝ) ^ (-(S : ℤ)) ≤ Λ / 2 := by
    rw [hSc]
    exact audit_runCount_bound hΛ
  constructor
  · let A := {ω | ‖gradient f (runOutput (r (p.selected ω)) ω)‖ ^ 2 ≤ ε}
    have hmono : Aᶜ ⊆ {ω | 4 * (2 * L * firstBound L σ D (initialRadius f L x₀) N +
        3 * (1 + Real.sqrt (3 * Real.log (2 * (S + 1) / Λ))) ^ 2 * σ ^ 2 / T) ≤
          ‖gradient f (runOutput (r (p.selected ω)) ω)‖ ^ 2} := by
      intro ω hω
      exact hth.trans (le_of_lt (lt_of_not_ge hω))
    have hm : MeasurableSet A := by
      have hc : Measurable (fun ω => runOutput (r (p.selected ω)) ω) :=
        (measurable_from_prod_countable_right
          (f := fun z : Fin S × Ω => runOutput (r z.1) z.2)
          (fun s => ((p.knownCandidate s 0).mono (p.subordinate 0)).measurable)).comp
            (p.measurableSelected.prodMk (measurable_id : Measurable (fun ω : Ω => ω)))
      exact measurableSet_le ((audit_gradient_continuous hf).measurable.comp hc |>.norm.pow_const 2) measurable_const
    have hcomp := measureReal_add_measureReal_compl (μ := μ) hm
    have hbound := (measureReal_mono (μ := μ) hmono).trans hh
    simp only [measureReal_def] at hbound
    change 1 - Λ ≤ (μ A).toReal
    change (μ A).toReal + (μ Aᶜ).toReal = _ at hcomp
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hcomp
    linarith
  · intro ω
    exact audit_real_call_budget (fun s => (r s).R ω) hTc
def AuditHilbertTail : Prop :=
  ∀ (n T : ℕ), 0 < T →
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : ℕ → MeasurableSpace Ω) (a : Fin T → Ω → AuditE n) (σ : ℝ),
    0 < σ → Monotone h → (∀ k, h k ≤ m) →
    (∀ k, MemLp (a k) 2 μ) →
    (∀ k, StronglyMeasurable[h (k.val + 1)] (a k)) →
    (∀ k, μ[a k | h k.val] =ᵐ[μ] 0) →
    (∀ k, Integrable (fun ω => Real.exp (‖a k ω‖ ^ 2 / σ ^ 2)) μ) →
    (∀ k, μ[fun ω => Real.exp (‖a k ω‖ ^ 2 / σ ^ 2) | h k.val] ≤ᵐ[μ]
      fun _ => Real.exp 1) →
    ∀ t : ℝ, 0 < t →
    (μ {ω | 2 * (1 + t) ^ 2 * T * σ ^ 2 ≤ ‖∑ k, a k ω‖ ^ 2}).toReal ≤
      Real.exp (-t ^ 2 / 3)

lemma audit_post_light_tail_of_hilbertTail (hHilbert : AuditHilbertTail)
    {n S T : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {c : Fin S → Ω → AuditE n}
    (p : AuditPost n S T Ω c) (s : Fin S) (f : AuditE n → ℝ) {σ t : ℝ}
    (hT : 0 < T) (hσ : 0 < σ) (ht : 0 < t)
    (hg : ∀ k, StronglyMeasurable[p.history k] (fun ω => gradient f (c s ω)))
    (ho : OracleA1 μ f σ p.history (fun _ => c s) (p.H s))
    (hl : LightTail μ f σ p.history (fun _ => c s) (p.H s)) :
    (μ {ω | 2 * (1 + t) ^ 2 * (σ ^ 2 / T) ≤
      ‖(1 / (T : ℝ)) • ∑ k, p.H s k ω - gradient f (c s ω)‖ ^ 2}).toReal ≤
        Real.exp (-t ^ 2 / 3) := by
  have ht' : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  have he (ω : Ω) : (1 / (T : ℝ)) • ∑ k, p.H s k ω - gradient f (c s ω) =
      (1 / (T : ℝ)) • ∑ k, (p.H s k ω - gradient f (c s ω)) := by
    rw [Finset.sum_sub_distrib, smul_sub]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel ht', one_smul]
  have hh := hHilbert n T hT Ω μ p.history
    (fun k ω => p.H s k ω - gradient f (c s ω)) σ hσ p.increasing p.subordinate
    (fun k => (ho k).1)
    (fun k => (p.adaptedSamples s k).sub (hg (k.val + 1)))
    (fun k => (ho k).2.1) (fun k => (hl k).1) (fun k => (hl k).2) t ht
  have hsub : {ω | 2 * (1 + t) ^ 2 * (σ ^ 2 / T) ≤
      ‖(1 / (T : ℝ)) • ∑ k, p.H s k ω - gradient f (c s ω)‖ ^ 2} ⊆
      {ω | 2 * (1 + t) ^ 2 * T * σ ^ 2 ≤
        ‖∑ k, (p.H s k ω - gradient f (c s ω))‖ ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hω
    have hm := mul_le_mul_of_nonneg_right hω (sq_nonneg (T : ℝ))
    field_simp at hm
    nlinarith
  exact (measureReal_mono (μ := μ) hsub).trans hh

lemma audit_twoPhase_light_tail_of_hilbertTail (hHilbert : AuditHilbertTail) {n S T : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : AuditE n → ℝ} {L σ B t : ℝ}
    (hf : SmoothObjective f L) (hσ : 0 < σ) (hB : 0 < B) (hT : 0 < T) (ht : 0 < t)
    (c : Fin S → Ω → AuditE n) (p : AuditPost n S T Ω c)
    (hi : iIndepFun c μ)
    (hc : ∀ s, Integrable (fun ω => ‖gradient f (c s ω)‖ ^ 2) μ)
    (hb : ∀ s, (∫ ω, ‖gradient f (c s ω)‖ ^ 2 ∂μ) ≤ L * B)
    (ho : ∀ s, FirstOracle μ f σ p.history (fun _ => c s) (p.H s))
    (hl : ∀ s, LightTail μ f σ p.history (fun _ => c s) (p.H s)) :
    (μ {ω | 4 * (2 * L * B + 3 * (1 + t) ^ 2 * σ ^ 2 / T) ≤
      ‖gradient f (c (p.selected ω) ω)‖ ^ 2}).toReal ≤
        (S + 1) * Real.exp (-t ^ 2 / 3) + (2 : ℝ) ^ (-(S : ℤ)) := by
  classical
  have hgc := audit_gradient_continuous hf
  let A : Fin S → Set Ω := fun s => {ω | 2 * L * B ≤ ‖gradient f (c s ω)‖ ^ 2}
  let E : Fin S → Set Ω := fun s => {ω | 2 * (1 + t) ^ 2 * (σ ^ 2 / T) ≤
    ‖(1 / (T : ℝ)) • ∑ k, p.H s k ω - gradient f (c s ω)‖ ^ 2}
  have ha (s : Fin S) : (μ (A s)).toReal ≤ 1 / 2 := by
    have hm : MemLp (fun ω => gradient f (c s ω)) 2 μ :=
      (memLp_two_iff_integrable_sq_norm
        (hgc.comp_stronglyMeasurable ((p.knownCandidate s 0).mono (p.subordinate 0))).aestronglyMeasurable).2 (hc s)
    simpa [A, mul_assoc] using audit_markov_sq hm (mul_pos hf.1 hB) (by norm_num : (0 : ℝ) < 2) (hb s)
  have he (s : Fin S) : (μ (E s)).toReal ≤ Real.exp (-t ^ 2 / 3) := by
    rcases ho s with ⟨Ξ, mΞ, G, ξ, hξ, hG, ho⟩
    exact audit_post_light_tail_of_hilbertTail hHilbert p s f hT hσ ht
      (fun k => hgc.comp_stronglyMeasurable (p.knownCandidate s k)) ho (hl s)
  have hint : (μ (⋂ s, A s)).toReal ≤ (2 : ℝ) ^ (-(S : ℤ)) := by
    have hh := hi.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun _ => {x | 2 * L * B ≤ ‖gradient f x‖ ^ 2})
      (fun _ _ => isClosed_le continuous_const (hgc.norm.pow 2) |>.measurableSet)
    simp only [Finset.mem_univ, Set.iInter_true] at hh
    change μ (⋂ s, A s) = ∏ s, μ (A s) at hh
    rw [hh, ENNReal.toReal_prod]
    calc
      _ ≤ ∏ _ : Fin S, (1 / 2 : ℝ) := Finset.prod_le_prod₀
        (fun _ _ => ENNReal.toReal_nonneg) (fun s _ => ha s)
      _ = (2 : ℝ) ^ (-(S : ℤ)) := by simp [zpow_neg, zpow_natCast]
  have hsub : {ω | 4 * (2 * L * B + 3 * (1 + t) ^ 2 * σ ^ 2 / T) ≤
      ‖gradient f (c (p.selected ω) ω)‖ ^ 2} ⊆ (⋂ s, A s) ∪ (⋃ s, E s) := by
    intro ω hω
    by_contra hh
    have hna : ω ∉ ⋂ s, A s := fun h => hh (Or.inl h)
    have hne : ∀ s, ω ∉ E s := fun s h => hh (Or.inr (Set.mem_iUnion.2 ⟨s, h⟩))
    simp only [Set.mem_iInter, not_forall] at hna
    obtain ⟨j, hj⟩ := hna
    have hj' : ‖gradient f (c j ω)‖ ^ 2 < 2 * L * B := lt_of_not_ge hj
    have hei (s : Fin S) : ‖(1 / (T : ℝ)) • ∑ k, p.H s k ω - gradient f (c s ω)‖ ^ 2 ≤ 2 * (1 + t) ^ 2 * (σ ^ 2 / T) :=
      le_of_lt (lt_of_not_ge (hne s))
    have hs := audit_selection_bound (fun s => gradient f (c s ω))
      (fun s => (1 / (T : ℝ)) • ∑ k, p.H s k ω) (p.selected ω) j
      (p.minimizes ω j) (hei _) (hei j)
    have hs' : ‖gradient f (c (p.selected ω) ω)‖ ^ 2 <
        4 * (2 * L * B + 3 * (1 + t) ^ 2 * σ ^ 2 / T) := by
      simp only [mul_div_assoc] at hs ⊢
      nlinarith
    exact (not_lt_of_ge hω) hs'
  have hh := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  have hu := measureReal_iUnion_fintype_le (μ := μ) E
  have hsum : (∑ s, (μ (E s)).toReal) ≤ (S : ℝ) * Real.exp (-t ^ 2 / 3) := by
    calc
      _ ≤ ∑ _ : Fin S, Real.exp (-t ^ 2 / 3) := Finset.sum_le_sum (fun s _ => he s)
      _ = _ := by simp [div_eq_mul_inv]
  simp only [measureReal_def] at hh hu
  have hinc : (S : ℝ) * Real.exp (-t ^ 2 / 3) ≤ (S + 1 : ℝ) * Real.exp (-t ^ 2 / 3) := by
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  linarith

lemma claim_1_of_hilbertTail (hHilbert : AuditHilbertTail) : claim_1 := by
  intro n N S T hn hN hS hT Ω m μ hμ f L σ D x₀ hf hσ hD r hr hind p hp hlight
  classical
  have hb (s : Fin S) := (prove_claim_2 n N hn hN Ω μ f L σ D x₀ hf hσ hD
    (r s) (hr s).1 (hr s).2).1
  have hb' (s : Fin S) : (∫ ω, ‖gradient f (runOutput (r s) ω)‖ ^ 2 ∂μ) ≤
      L * firstBound L σ D (initialRadius f L x₀) N := by
    have hh := mul_le_mul_of_nonneg_left (hb s) hf.1.le
    simpa [← mul_assoc, hf.1.ne'] using hh
  have htail := fun {t : ℝ} (ht : 0 < t) =>
    audit_twoPhase_light_tail_of_hilbertTail hHilbert hf hσ
      (audit_firstBound_pos hf.1 hσ hD hN) hT ht
      (c := fun s => runOutput (r s)) (p := p) (hi := hind)
      (hc := fun s => (hr s).1.2.1) (hb := hb') (ho := hp) (hl := hlight.2)
  constructor
  · intro t ht
    exact htail ht
  · intro ε Λ hε hΛ hΛ1 hSc hNc hTc
    exact audit_light_part_b hN hT hf hσ hD r p (fun _ ht => htail ht)
      ε Λ hε hΛ hΛ1 hSc hNc hTc

end Audit.A4055
