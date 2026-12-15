import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3872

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

noncomputable def standardGaussian (n : ℕ) : Measure (AuditE n) :=
  (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
    (EuclideanSpace.equiv (Fin n) ℝ).symm

noncomputable def gaussianSmooth {n : ℕ} (f : AuditE n → ℝ) (η : ℝ)
    (x : AuditE n) : ℝ := ∫ u, f (x + η • u) ∂standardGaussian n

noncomputable def finiteDifference {n : ℕ} {Ξ : Type} (F : AuditE n → Ξ → ℝ)
    (η : ℝ) (x : AuditE n) (ξ : Ξ) (u : AuditE n) : AuditE n :=
  ((F (x + η • u) ξ - F x ξ) / η) • u

def firstWeight {N : ℕ} (L : ℝ) (γ : Fin N → ℝ) (k : Fin N) : ℝ :=
  2 * γ k - L * γ k ^ 2

def zeroWeight {N : ℕ} (n : ℕ) (L : ℝ) (γ : Fin N → ℝ) (k : Fin N) : ℝ :=
  γ k - 2 * L * (n + 4) * γ k ^ 2

lemma firstWeight_positive {N : ℕ} {L : ℝ} {γ : Fin N → ℝ}
    (hL : 0 < L) (hγ : ∀ k, 0 < γ k ∧ γ k < 2 / L) (k : Fin N) :
    0 < firstWeight L γ k := by
  have hu : γ k * L < 2 := (lt_div_iff₀ hL).mp (hγ k).2
  have hp := mul_pos (hγ k).1 (sub_pos.mpr hu)
  dsimp [firstWeight]
  nlinarith


lemma zeroWeight_positive {n N : ℕ} {L : ℝ} {γ : Fin N → ℝ}
    (hL : 0 < L) (hγ : ∀ k, 0 < γ k ∧ γ k < 1 / (2 * (n + 4) * L))
    (k : Fin N) : 0 < zeroWeight n L γ k := by
  have hc : 0 < 2 * (n + 4 : ℝ) * L := by positivity
  have hu := (lt_div_iff₀ hc).mp (hγ k).2
  have hp := mul_pos (hγ k).1 (sub_pos.mpr hu)
  dsimp [zeroWeight]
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

noncomputable def zeroStep (n : ℕ) (L σ D : ℝ) (N : ℕ) : ℝ :=
  (1 / Real.sqrt (n + 4)) * min (1 / (4 * L * Real.sqrt (n + 4)))
    (D / (σ * Real.sqrt N))

noncomputable def firstBound (L σ D d : ℝ) (N : ℕ) : ℝ :=
  L * d ^ 2 / N + (D + d ^ 2 / D) * σ / Real.sqrt N

noncomputable def zeroBound (n : ℕ) (L σ D d : ℝ) (N : ℕ) : ℝ :=
  12 * (n + 4) * L * d ^ 2 / N +
    4 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D)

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

def ZeroOracle {n K : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : AuditE n → ℝ) (L σ η : ℝ)
    (history : ℕ → MeasurableSpace Ω) (X H : Fin K → Ω → AuditE n) : Prop :=
  ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (ρ : Fin K → Measure Ξ)
    (F : AuditE n → Ξ → ℝ) (ξ : Fin K → Ω → Ξ) (u : Fin K → Ω → AuditE n),
    (∀ k, IsProbabilityMeasure (ρ k)) ∧
    (∀ k, ∀ᵐ z ∂ρ k, Differentiable ℝ (fun x => F x z) ∧
      ∀ x y, ‖gradient (fun a => F a z) y - gradient (fun a => F a z) x‖ ≤ L * ‖y-x‖) ∧
    (∀ k x, Integrable (F x) (ρ k) ∧ (∫ z, F x z ∂ρ k) = f x) ∧
    (∀ k, Measurable (ξ k) ∧ μ.map (ξ k) = ρ k ∧
      @Measurable Ω Ξ (history (k.val + 1)) _ (ξ k)) ∧
    (∀ k, Measurable (u k) ∧ μ.map (u k) = standardGaussian n ∧
      StronglyMeasurable[history (k.val + 1)] (u k)) ∧
    (∀ k, Indep (MeasurableSpace.comap (u k) inferInstance)
      (history k.val ⊔ MeasurableSpace.comap (ξ k) inferInstance) μ) ∧
    (∀ k ω, H k ω = finiteDifference F η (X k ω) (ξ k ω) (u k ω)) ∧
    OracleA1 μ f σ history X (fun k ω => gradient (fun a => F a (ξ k ω)) (X k ω)) ∧
    (∀ k, Integrable (fun ω => F (X k ω) (ξ k ω)) μ ∧
      μ[fun ω => F (X k ω) (ξ k ω) | history k.val] =ᵐ[μ] fun ω => f (X k ω)) ∧
    Measurable (Function.uncurry F) ∧
    (∀ k, MemLp (H k) 2 μ) ∧
    (∀ k (v : AuditE n), Integrable (fun ω => F (X k ω + v) (ξ k ω)) μ ∧
      μ[fun ω => F (X k ω + v) (ξ k ω) | history k.val] =ᵐ[μ]
        fun ω => f (X k ω + v)) ∧
    (∀ k, MemLp (fun ω => gradient (fun a => F a (ξ k ω)) (X k ω)) 2 μ)

def claim_1 : Prop :=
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

def claim_2 : Prop :=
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

noncomputable def firstSamples (S : ℕ) (σ ε Λ : ℝ) : ℕ :=
  ⌈24 * (S + 1) * σ ^ 2 / (Λ * ε)⌉₊

noncomputable def lightSamples (S : ℕ) (σ ε Λ : ℝ) : ℕ :=
  ⌈24 * σ ^ 2 / ε * (1 + Real.sqrt (3 * Real.log (2 * (S + 1) / Λ))) ^ 2⌉₊

def FirstTwoPhase (light : Bool) : Prop :=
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
    (light = true →
      (∀ s, LightTail μ f σ (r s).history (fun k => (r s).X k.val) (r s).H) ∧
      (∀ s, LightTail μ f σ p.history (fun _ => runOutput (r s)) (p.H s))) →
    (∀ t : ℝ, 0 < t →
      (μ {ω | (if light then
        4 * (2 * L * firstBound L σ D (initialRadius f L x₀) N +
          3 * (1 + t) ^ 2 * σ ^ 2 / T)
        else 2 * (4 * L * firstBound L σ D (initialRadius f L x₀) N +
          3 * t * σ ^ 2 / T)) ≤
        ‖gradient f (runOutput (r (p.selected ω)) ω)‖ ^ 2}).toReal ≤
        (if light then (S + 1) * Real.exp (-t ^ 2 / 3) else (S + 1) / t) +
          (2 : ℝ) ^ (-(S : ℤ))) ∧
    (∀ ε Λ : ℝ, 0 < ε → 0 < Λ → Λ < 1 →
      S = runCount Λ → N = firstIterations L σ D (initialRadius f L x₀) ε →
      T = (if light then lightSamples S σ ε Λ else firstSamples S σ ε Λ) →
      success μ f p ε Λ ∧
      ∀ ω, (∑ s, (((r s).R ω).val + 1 + T)) ≤ S * (N + T))

def claim_3 : Prop := FirstTwoPhase false

def claim_4 : Prop := FirstTwoPhase true

def claim_5 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (f : AuditE n → ℝ) (L η : ℝ),
    SmoothObjective f L → 0 < η →
    (∀ x, Integrable (fun u => f (x + η • u)) (standardGaussian n)) ∧
    Differentiable ℝ (gaussianSmooth f η) ∧
    (∀ x, Integrable (fun u => ((f (x + η • u) - f x) / η) • u)
      (standardGaussian n) ∧ gradient (gaussianSmooth f η) x =
        ∫ u, ((f (x + η • u) - f x) / η) • u ∂standardGaussian n) ∧
    (∃ Lη : ℝ, 0 ≤ Lη ∧ Lη ≤ L ∧ ∀ x y,
      ‖gradient (gaussianSmooth f η) y - gradient (gaussianSmooth f η) x‖ ≤ Lη * ‖y-x‖) ∧
    (∀ x, |gaussianSmooth f η x - f x| ≤ η ^ 2 / 2 * L * n ∧
      ‖gradient (gaussianSmooth f η) x - gradient f x‖ ≤
        η / 2 * L * (n + 3 : ℝ) ^ (3 / 2 : ℝ)) ∧
    (∀ x, Integrable (fun u => (f (x + η • u) - f x) ^ 2 * ‖u‖ ^ 2)
      (standardGaussian n) ∧
      (1 / η ^ 2) * (∫ u, (f (x + η • u) - f x) ^ 2 * ‖u‖ ^ 2 ∂standardGaussian n) ≤
        η ^ 2 / 2 * L ^ 2 * (n + 6 : ℝ) ^ 3 + 2 * (n + 4) * ‖gradient f x‖ ^ 2)

def claim_6 : Prop :=
  ∀ (n N : ℕ), 0 < n → 0 < N →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : AuditE n → ℝ) (L σ η : ℝ) (x₀ : AuditE n) (γ : Fin N → ℝ),
    SmoothObjective f L → 0 ≤ σ → 0 < η →
    (∀ k, 0 < γ k ∧ γ k < 1 / (2 * (n + 4) * L)) →
    ∀ r : AuditRun n N Ω μ x₀ γ (zeroWeight n L γ),
    RunIntegrable μ f r → ZeroOracle μ f L σ η r.history (fun k => r.X k.val) r.H →
    (1 / L) * (∫ ω, ‖gradient f (runOutput r ω)‖ ^ 2 ∂μ) ≤
      (initialRadius f L x₀ ^ 2 + 2 * η ^ 2 * (n + 4) *
        (1 + L * (n + 4) ^ 2 * ∑ k, (γ k / 4 + L * γ k ^ 2)) +
          2 * (n + 4) * σ ^ 2 * ∑ k, γ k ^ 2) / (∑ k, zeroWeight n L γ k) ∧
    (ConvexOn ℝ Set.univ f → ∀ xstar, IsMinOn f Set.univ xstar →
      (∫ ω, f (runOutput r ω) - optimum f ∂μ) ≤
        (‖x₀-xstar‖ ^ 2 + 2 * η ^ 2 * L * (n + 4) *
          (∑ k, (γ k + L * (n + 4) ^ 2 * γ k ^ 2)) +
            2 * (n + 4) * σ ^ 2 * ∑ k, γ k ^ 2) / (2 * ∑ k, zeroWeight n L γ k))

def claim_7 : Prop :=
  ∀ (n N : ℕ), 0 < n → 0 < N →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : AuditE n → ℝ) (L σ D η : ℝ) (x₀ : AuditE n),
    SmoothObjective f L → 0 < σ → 0 < D → 0 < η →
    η ≤ initialRadius f L x₀ / ((n + 4) * Real.sqrt (2 * N)) →
    ∀ r : AuditRun n N Ω μ x₀ (fun _ => zeroStep n L σ D N)
      (zeroWeight n L (fun _ => zeroStep n L σ D N)),
    RunIntegrable μ f r → ZeroOracle μ f L σ η r.history (fun k => r.X k.val) r.H →
    (1 / L) * (∫ ω, ‖gradient f (runOutput r ω)‖ ^ 2 ∂μ) ≤
      zeroBound n L σ D (initialRadius f L x₀) N ∧
    (ConvexOn ℝ Set.univ f → ∀ xstar, IsMinOn f Set.univ xstar →
      η ≤ ‖x₀-xstar‖ / Real.sqrt (n + 4) →
      (∫ ω, f (runOutput r ω) - optimum f ∂μ) ≤
        5 * L * (n + 4) * ‖x₀-xstar‖ ^ 2 / N +
          2 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + ‖x₀-xstar‖ ^ 2 / D))

noncomputable def zeroIterations (n : ℕ) (L σ D d ε : ℝ) : ℕ :=
  ⌈max (12 * (n + 4) * (6 * L * d) ^ 2 / ε)
    ((72 * L * Real.sqrt (n + 4) * (D + d ^ 2 / D) * σ / ε) ^ 2)⌉₊

noncomputable def zeroSamples (n S : ℕ) (σ ε Λ : ℝ) : ℕ :=
  ⌈24 * (n + 4) * (S + 1) / Λ * max 1 (6 * σ ^ 2 / ε)⌉₊

def claim_8 : Prop :=
  ∀ (n N S T : ℕ), 0 < n → 0 < N → 0 < S → 0 < T →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : AuditE n → ℝ) (L σ D η : ℝ) (x₀ : AuditE n),
    SmoothObjective f L → 0 < σ → 0 < D → 0 < η →
    η ≤ initialRadius f L x₀ / ((n + 4) * Real.sqrt (2 * N)) →
    ∀ r : Fin S → AuditRun n N Ω μ x₀ (fun _ => zeroStep n L σ D N)
      (zeroWeight n L (fun _ => zeroStep n L σ D N)),
    (∀ s, RunIntegrable μ f (r s) ∧
      ZeroOracle μ f L σ η (r s).history (fun k => (r s).X k.val) (r s).H) →
    iIndepFun (fun s ω => runOutput (r s) ω) μ →
    ∀ p : AuditPost n S T Ω (fun s => runOutput (r s)),
    (∀ s, ZeroOracle μ f L σ η p.history (fun _ => runOutput (r s)) (p.H s)) →
    (∀ t : ℝ, 0 < t →
      (μ {ω | 8 * L * zeroBound n L σ D (initialRadius f L x₀) N +
        3 * (n + 4) * L ^ 2 * initialRadius f L x₀ ^ 2 / (2 * N) +
        24 * (n + 4) * t / T *
          (L * zeroBound n L σ D (initialRadius f L x₀) N +
            (n + 4) * L ^ 2 * initialRadius f L x₀ ^ 2 / N + σ ^ 2) ≤
        ‖gradient f (runOutput (r (p.selected ω)) ω)‖ ^ 2}).toReal ≤
        (S + 1) / t + (2 : ℝ) ^ (-(S : ℤ))) ∧
    (∀ ε Λ : ℝ, 0 < ε → 0 < Λ → Λ < 1 →
      S = runCount Λ → N = zeroIterations n L σ D (initialRadius f L x₀) ε →
      T = zeroSamples n S σ ε Λ → success μ f p ε Λ ∧
      ∀ ω, 2 * (∑ s, (((r s).R ω).val + 1 + T)) ≤ 2 * S * (N + T))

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

theorem claim_2_of_claim_1 (hmain : claim_1) : claim_2 := by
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

lemma audit_integral_sum_sq {n : ℕ} {Ω ι : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (a : ι → Ω → AuditE n)
    (ha : ∀ i ∈ s, MemLp (a i) 2 μ)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∫ ω, inner ℝ (a i ω) (a j ω) ∂μ) = 0) :
    (∫ ω, ‖∑ i ∈ s, a i ω‖ ^ 2 ∂μ) = ∑ i ∈ s, ∫ ω, ‖a i ω‖ ^ 2 ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hm := ha i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, MemLp (a j) 2 μ := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have horth : (∫ ω, inner ℝ (a i ω) (∑ j ∈ s, a j ω) ∂μ) = 0 := by
      simp_rw [inner_sum]
      rw [integral_finsetSum s (fun j hj => audit_integrable_inner hm (hs j hj))]
      apply Finset.sum_eq_zero
      intro j hj
      exact ho i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun hij => hi (hij ▸ hj))
    simp_rw [Finset.sum_insert hi]
    rw [audit_integral_add_sq hm (memLp_finsetSum s hs) horth,
      ih hs (fun j hj k hk hne => ho j (Finset.mem_insert_of_mem hj)
        k (Finset.mem_insert_of_mem hk) hne)]

lemma audit_martingale_sum_sq {n T : ℕ} {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h : ℕ → MeasurableSpace Ω)
    (hincr : Monotone h) (hsub : ∀ k, h k ≤ m) (a : Fin T → Ω → AuditE n)
    (ha : ∀ k, MemLp (a k) 2 μ)
    (had : ∀ k, StronglyMeasurable[h (k.val + 1)] (a k))
    (hz : ∀ k, μ[a k | h k.val] =ᵐ[μ] 0) :
    (∫ ω, ‖∑ k, a k ω‖ ^ 2 ∂μ) = ∑ k, ∫ ω, ‖a k ω‖ ^ 2 ∂μ := by
  apply audit_integral_sum_sq Finset.univ a (fun k _ => ha k)
  intro i _ j _ hij
  have ordered : ∀ i j : Fin T, i.val < j.val →
      (∫ ω, inner ℝ (a i ω) (a j ω) ∂μ) = 0 := by
    intro i j hij
    exact audit_conditional_orthogonality (hsub j.val) (ha i) (ha j)
      ((had i).mono (hincr (Nat.succ_le_of_lt hij))) (hz j)
  rcases lt_or_gt_of_ne (fun he => hij (Fin.ext he)) with hij | hji
  · exact ordered i j hij
  · simpa only [real_inner_comm] using ordered j i hji

lemma audit_martingale_mean_sq {n T : ℕ} {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h : ℕ → MeasurableSpace Ω)
    (hincr : Monotone h) (hsub : ∀ k, h k ≤ m) (a : Fin T → Ω → AuditE n)
    (ha : ∀ k, MemLp (a k) 2 μ)
    (had : ∀ k, StronglyMeasurable[h (k.val + 1)] (a k))
    (hz : ∀ k, μ[a k | h k.val] =ᵐ[μ] 0) {σ : ℝ}
    (hv : ∀ k, (∫ ω, ‖a k ω‖ ^ 2 ∂μ) ≤ σ ^ 2) (hT : 0 < T) :
    (∫ ω, ‖(1 / (T : ℝ)) • ∑ k, a k ω‖ ^ 2 ∂μ) ≤ σ ^ 2 / T := by
  have ht : (0 : ℝ) < T := Nat.cast_pos.2 hT
  simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_const_mul, audit_martingale_sum_sq h hincr hsub a ha had hz]
  calc
    _ ≤ (1 / (T : ℝ)) ^ 2 * ∑ _ : Fin T, σ ^ 2 := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hv k)) (sq_nonneg _)
    _ = σ ^ 2 / T := by simp; field_simp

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

lemma audit_post_error_sq {n S T : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {c : Fin S → Ω → AuditE n}
    (p : AuditPost n S T Ω c) (s : Fin S) (f : AuditE n → ℝ) (σ : ℝ)
    (hT : 0 < T)
    (hg : ∀ k, StronglyMeasurable[p.history k] (fun ω => gradient f (c s ω)))
    (ho : OracleA1 μ f σ p.history (fun _ => c s) (p.H s)) :
    (∫ ω, ‖(1 / (T : ℝ)) • ∑ k, p.H s k ω - gradient f (c s ω)‖ ^ 2 ∂μ) ≤
      σ ^ 2 / T := by
  have ht : (T : ℝ) ≠ 0 := (Nat.cast_pos.2 hT).ne'
  have he : ∀ ω, (1 / (T : ℝ)) • ∑ k, (p.H s k ω - gradient f (c s ω)) =
      (1 / (T : ℝ)) • ∑ k, p.H s k ω - gradient f (c s ω) := by
    intro ω
    rw [Finset.sum_sub_distrib, smul_sub]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel ht, one_smul]
  simp_rw [← he]
  exact audit_martingale_mean_sq p.history p.increasing p.subordinate
    (fun k ω => p.H s k ω - gradient f (c s ω)) (fun k => (ho k).1)
    (fun k => (p.adaptedSamples s k).sub (hg (k.val + 1)))
    (fun k => (ho k).2.1) (fun k => (ho k).2.2) hT

lemma audit_post_error_tail {n S T : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {c : Fin S → Ω → AuditE n}
    (p : AuditPost n S T Ω c) (s : Fin S) (f : AuditE n → ℝ) {σ t : ℝ}
    (hT : 0 < T) (hσ : 0 < σ) (ht : 0 < t)
    (hg : ∀ k, StronglyMeasurable[p.history k] (fun ω => gradient f (c s ω)))
    (ho : OracleA1 μ f σ p.history (fun _ => c s) (p.H s)) :
    (μ {ω | t * (σ ^ 2 / T) ≤
      ‖(1 / (T : ℝ)) • ∑ k, p.H s k ω - gradient f (c s ω)‖ ^ 2}).toReal ≤ 1 / t := by
  have ht' : (T : ℝ) ≠ 0 := (Nat.cast_pos.2 hT).ne'
  have he : (fun ω => (1 / (T : ℝ)) • ∑ k, p.H s k ω - gradient f (c s ω)) =
      (fun ω => (1 / (T : ℝ)) • ∑ k, (p.H s k ω - gradient f (c s ω))) := by
    funext ω
    rw [Finset.sum_sub_distrib, smul_sub]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel ht', one_smul]
  have hm : MemLp (fun ω => (1 / (T : ℝ)) • ∑ k, p.H s k ω -
      gradient f (c s ω)) 2 μ := by
    rw [he]
    exact (memLp_finsetSum Finset.univ (fun k _ => (ho k).1)).const_smul (1 / (T : ℝ))
  exact audit_markov_sq hm (div_pos (sq_pos_of_pos hσ) (Nat.cast_pos.2 hT)) ht
    (audit_post_error_sq p s f σ hT hg ho)

noncomputable def auditGaussianPolynomial : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 => (auditGaussianPolynomial k).derivative + Polynomial.X * auditGaussianPolynomial k

lemma audit_gaussian_polynomial_deriv (p : Polynomial ℝ) :
    deriv (fun t : ℝ => p.eval t * Real.exp (t ^ 2 / 2)) =
      fun t => (p.derivative + Polynomial.X * p).eval t * Real.exp (t ^ 2 / 2) := by
  funext t
  have he : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2))
      (Real.exp (t ^ 2 / 2) * t) t := by
    convert (((hasDerivAt_id t).pow 2).div_const 2).exp using 1 <;>
      simp [Pi.pow_apply, id_eq]
  have hp := ((p.hasDerivAt t).mul he).deriv
  change deriv (fun s => p.eval s * Real.exp (s ^ 2 / 2)) t =
    p.derivative.eval t * Real.exp (t ^ 2 / 2) +
      p.eval t * (Real.exp (t ^ 2 / 2) * t) at hp
  rw [hp]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  ring

lemma audit_gaussian_iterated_deriv (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t => (auditGaussianPolynomial k).eval t * Real.exp (t ^ 2 / 2) := by
  induction k with
  | zero => simp [auditGaussianPolynomial]
  | succ k hk =>
    rw [iteratedDeriv_succ, hk, audit_gaussian_polynomial_deriv]
    rfl

lemma audit_gaussian_moment (k : ℕ) :
    (∫ t : ℝ, t ^ k ∂gaussianReal 0 1) = (auditGaussianPolynomial k).eval 0 := by
  have hm := iteratedDeriv_mgf_zero (X := fun t : ℝ => t)
    (μ := gaussianReal 0 1) (by simp) k
  simp only [Pi.pow_apply] at hm
  rw [← hm, mgf_fun_id_gaussianReal]
  simp only [NNReal.coe_one, zero_mul, one_mul, zero_add]
  rw [audit_gaussian_iterated_deriv]
  simp

lemma audit_gaussian_moments :
    (∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1) = 1 ∧
    (∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1) = 3 ∧
    (∫ t : ℝ, t ^ 6 ∂gaussianReal 0 1) = 15 ∧
    (∫ t : ℝ, t ^ 1 ∂gaussianReal 0 1) = 0 ∧
    (∫ t : ℝ, t ^ 3 ∂gaussianReal 0 1) = 0 ∧
    (∫ t : ℝ, t ^ 5 ∂gaussianReal 0 1) = 0 := by
  simp only [audit_gaussian_moment]
  norm_num [auditGaussianPolynomial, Polynomial.derivative_add, Polynomial.derivative_mul]

lemma audit_standardGaussian_map_measurable (n : ℕ) :
    Measurable (EuclideanSpace.equiv (Fin n) ℝ).symm := by
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous_of_finiteDimensional.measurable

lemma audit_standardGaussian_probability (n : ℕ) :
    IsProbabilityMeasure (standardGaussian n) := by
  unfold standardGaussian
  infer_instance

lemma audit_gaussian_norm_second_moment (n : ℕ) :
    (∫ u, ‖u‖ ^ 2 ∂standardGaussian n) = n := by
  have hi : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq (memLp_id_gaussianReal 2).aestronglyMeasurable).1
      (memLp_id_gaussianReal 2)
  have his : ∀ i : Fin n, Integrable (fun u : Fin n → ℝ => (u i) ^ 2)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    intro i
    exact integrable_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i) hi
  have hes : ∀ i : Fin n, (∫ u : Fin n → ℝ, (u i) ^ 2
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) = 1 := by
    intro i
    rw [integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1)
      (i := i) hi.aestronglyMeasurable]
    exact audit_gaussian_moments.1
  unfold standardGaussian
  rw [integral_map (audit_standardGaussian_map_measurable n).aemeasurable
    (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  change (∫ u : Fin n → ℝ, ∑ i, (u i) ^ 2
    ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) = n
  rw [integral_finsetSum Finset.univ
    (f := fun i (u : Fin n → ℝ) => (u i) ^ 2)
    (fun i _ => his i)]
  simp_rw [hes]
  simp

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
theorem prove_claim_1 : claim_1 := by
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

theorem prove_claim_2 : claim_2 := claim_2_of_claim_1 prove_claim_1

lemma audit_firstBound_pos {L σ D d : ℝ} {N : ℕ}
    (hL : 0 < L) (hσ : 0 < σ) (hD : 0 < D) (hN : 0 < N) :
    0 < firstBound L σ D d N := by
  unfold firstBound
  have hd : 0 < D + d ^ 2 / D := add_pos_of_pos_of_nonneg hD (by positivity)
  exact add_pos_of_nonneg_of_pos (by positivity)
    (div_pos (mul_pos hd hσ) (Real.sqrt_pos.2 (Nat.cast_pos.2 hN)))

lemma audit_twoPhase_tail {n S T : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : AuditE n → ℝ} {L σ B t : ℝ}
    (hf : SmoothObjective f L) (hσ : 0 < σ) (hB : 0 < B) (hT : 0 < T) (ht : 0 < t)
    (c : Fin S → Ω → AuditE n) (p : AuditPost n S T Ω c)
    (hi : iIndepFun c μ)
    (hc : ∀ s, Integrable (fun ω => ‖gradient f (c s ω)‖ ^ 2) μ)
    (hb : ∀ s, (∫ ω, ‖gradient f (c s ω)‖ ^ 2 ∂μ) ≤ L * B)
    (ho : ∀ s, FirstOracle μ f σ p.history (fun _ => c s) (p.H s)) :
    (μ {ω | 2 * (4 * L * B + 3 * t * σ ^ 2 / T) ≤
      ‖gradient f (c (p.selected ω) ω)‖ ^ 2}).toReal ≤
        (S + 1) / t + (2 : ℝ) ^ (-(S : ℤ)) := by
  classical
  have hgc := audit_gradient_continuous hf
  let A : Fin S → Set Ω := fun s => {ω | 2 * L * B ≤ ‖gradient f (c s ω)‖ ^ 2}
  let E : Fin S → Set Ω := fun s => {ω | t * (σ ^ 2 / T) ≤
    ‖(1 / (T : ℝ)) • ∑ k, p.H s k ω - gradient f (c s ω)‖ ^ 2}
  have ha (s : Fin S) : (μ (A s)).toReal ≤ 1 / 2 := by
    have hm : MemLp (fun ω => gradient f (c s ω)) 2 μ :=
      (memLp_two_iff_integrable_sq_norm
        (hgc.comp_stronglyMeasurable ((p.knownCandidate s 0).mono (p.subordinate 0))).aestronglyMeasurable).2 (hc s)
    simpa [A, mul_assoc] using audit_markov_sq hm (mul_pos hf.1 hB) (by norm_num : (0 : ℝ) < 2) (hb s)
  have he (s : Fin S) : (μ (E s)).toReal ≤ 1 / t := by
    rcases ho s with ⟨Ξ, mΞ, G, ξ, hξ, hG, ho⟩
    exact audit_post_error_tail p s f hT hσ ht
      (fun k => hgc.comp_stronglyMeasurable (p.knownCandidate s k)) ho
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
  have hsub : {ω | 2 * (4 * L * B + 3 * t * σ ^ 2 / T) ≤
      ‖gradient f (c (p.selected ω) ω)‖ ^ 2} ⊆ (⋂ s, A s) ∪ (⋃ s, E s) := by
    intro ω hω
    by_contra hh
    have hna : ω ∉ ⋂ s, A s := fun h => hh (Or.inl h)
    have hne : ∀ s, ω ∉ E s := fun s h => hh (Or.inr (Set.mem_iUnion.2 ⟨s, h⟩))
    simp only [Set.mem_iInter, not_forall] at hna
    obtain ⟨j, hj⟩ := hna
    have hj' : ‖gradient f (c j ω)‖ ^ 2 < 2 * L * B := lt_of_not_ge hj
    have hei (s : Fin S) : ‖(1 / (T : ℝ)) • ∑ k, p.H s k ω - gradient f (c s ω)‖ ^ 2 ≤ t * (σ ^ 2 / T) :=
      le_of_lt (lt_of_not_ge (hne s))
    have hs := audit_selection_bound (fun s => gradient f (c s ω))
      (fun s => (1 / (T : ℝ)) • ∑ k, p.H s k ω) (p.selected ω) j
      (p.minimizes ω j) (hei _) (hei j)
    have hs' : ‖gradient f (c (p.selected ω) ω)‖ ^ 2 <
        2 * (4 * L * B + 3 * t * σ ^ 2 / T) := by
      simp only [mul_div_assoc] at hs ⊢
      nlinarith
    exact (not_lt_of_ge hω) hs'
  have hh := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  have hu := measureReal_iUnion_fintype_le (μ := μ) E
  have hsum : (∑ s, (μ (E s)).toReal) ≤ (S : ℝ) / t := by
    calc
      _ ≤ ∑ _ : Fin S, 1 / t := Finset.sum_le_sum (fun s _ => he s)
      _ = _ := by simp [div_eq_mul_inv]
  simp only [measureReal_def] at hh hu
  have hinc : (S : ℝ) / t ≤ (S + 1 : ℝ) / t := by apply div_le_div_of_nonneg_right _ ht.le; linarith
  linarith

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

lemma audit_firstSamples_bound {S T : ℕ} {σ ε Λ : ℝ}
    (_hS : 0 < S) (hT : 0 < T) (_hσ : 0 < σ) (hε : 0 < ε) (hΛ : 0 < Λ)
    (h : T = firstSamples S σ ε Λ) :
    6 * (2 * (S + 1) / Λ) * σ ^ 2 / T ≤ ε / 2 := by
  have hh : 24 * (S + 1) * σ ^ 2 / (Λ * ε) ≤ (T : ℝ) := by
    rw [h]; exact Nat.le_ceil _
  have ht : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hh' := (div_le_iff₀ (mul_pos hΛ hε)).mp hh
  apply (div_le_iff₀ ht).2
  apply (mul_le_mul_iff_left₀ hΛ).mp
  field_simp
  nlinarith

theorem prove_claim_3 : claim_3 := by
  intro n N S T hn hN hS hT Ω m μ hμ f L σ D x₀ hf hσ hD r hr hind p hp _hlight
  classical
  have hb (s : Fin S) := (prove_claim_2 n N hn hN Ω μ f L σ D x₀ hf hσ hD
    (r s) (hr s).1 (hr s).2).1
  have hb' (s : Fin S) : (∫ ω, ‖gradient f (runOutput (r s) ω)‖ ^ 2 ∂μ) ≤
      L * firstBound L σ D (initialRadius f L x₀) N := by
    have hh := (mul_le_mul_of_nonneg_left (hb s) hf.1.le)
    simpa [← mul_assoc, hf.1.ne'] using hh
  have htail := fun {t : ℝ} (ht : 0 < t) => audit_twoPhase_tail hf hσ (audit_firstBound_pos hf.1 hσ hD hN) hT ht
    (c := fun s => runOutput (r s)) (p := p) (hi := hind)
    (hc := fun s => (hr s).1.2.1) (hb := hb') (ho := hp)
  constructor
  · intro t ht
    simpa only [Bool.false_eq_true, ↓reduceIte] using htail ht
  · intro ε Λ hε hΛ hΛ1 hSc hNc hTc
    have ht : 0 < 2 * ((S : ℝ) + 1) / Λ := by positivity
    have hh := htail ht
    have hbb := audit_firstIterations_bound hf.1 hσ hD hε hN hNc
    have hss := audit_firstSamples_bound hS hT hσ hε hΛ (by simpa using hTc)
    have hth : 2 * (4 * L * firstBound L σ D (initialRadius f L x₀) N +
        3 * (2 * (S + 1) / Λ) * σ ^ 2 / T) ≤ ε := by
      simp only [mul_div_assoc] at hss ⊢
      nlinarith
    have hcnt : (2 : ℝ) ^ (-(S : ℤ)) ≤ Λ / 2 := by rw [hSc]; exact audit_runCount_bound hΛ
    have heq : (S + 1 : ℝ) / (2 * (S + 1) / Λ) = Λ / 2 := by
      have hs : (S + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    rw [heq] at hh
    constructor
    · let A := {ω | ‖gradient f (runOutput (r (p.selected ω)) ω)‖ ^ 2 ≤ ε}
      have hmono : Aᶜ ⊆ {ω | 2 * (4 * L * firstBound L σ D (initialRadius f L x₀) N +
          3 * (2 * (S + 1) / Λ) * σ ^ 2 / T) ≤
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
      exact first_call_budget (fun s => (r s).R ω) T

lemma audit_smooth_descent_of_lipschitz {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖) (x v : AuditE n) :
    f (x + v) ≤ f x + inner ℝ (gradient f x) v + L / 2 * ‖v‖ ^ 2 := by
  let q : ℝ → ℝ := fun t => f (x + t • v) -
    (f x + t * inner ℝ (gradient f x) v + L / 2 * t ^ 2 * ‖v‖ ^ 2)
  have hd : ∀ t : ℝ, HasDerivAt q
      (inner ℝ (gradient f (x + t • v)) v -
        (inner ℝ (gradient f x) v + L * t * ‖v‖ ^ 2)) t := by
    intro t
    have hp : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hc := (hf (x + t • v)).hasFDerivAt.comp_hasDerivAt t hp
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
    have hl := hlip x (x + t • v)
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

open scoped ENNReal NNReal

lemma audit_gaussian_memLp (n : ℕ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun u : AuditE n => u) p (standardGaussian n) := by
  unfold standardGaussian
  apply (memLp_map_measure_iff (by fun_prop)
    (audit_standardGaussian_map_measurable n).aemeasurable).2
  apply MemLp.of_eval_piLp
  intro i
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)

lemma audit_gaussian_integrable_norm_pow (n k : ℕ) :
    Integrable (fun u : AuditE n => ‖u‖ ^ k) (standardGaussian n) := by
  let := audit_standardGaussian_probability n
  exact (audit_gaussian_memLp n k (by simp)).integrable_norm_pow'

set_option maxHeartbeats 2000000 in
lemma audit_smooth_abs_descent_of_lipschitz {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hL : 0 < L) (hdiff : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖) (x v : AuditE n) :
    |f (x + v) - f x - inner ℝ (gradient f x) v| ≤ L / 2 * ‖v‖ ^ 2 := by
  have hu := audit_smooth_descent_of_lipschitz hdiff hlip x v
  have hn : ∀ x, gradient (fun y => -f y) x = -gradient f x := by
    intro x
    simp [gradient]
  have hd : Differentiable ℝ (fun y => -f y) := hdiff.neg
  have hl : ∀ x y, ‖gradient (fun y => -f y) y -
      gradient (fun y => -f y) x‖ ≤ L * ‖y - x‖ := by
    intro x y
    simpa only [hn, neg_sub_neg, norm_sub_rev] using hlip x y
  have hb := audit_smooth_descent_of_lipschitz hd hl x v
  simp only [hn, inner_neg_left] at hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma audit_smooth_abs_descent {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) (x v : AuditE n) :
    |f (x + v) - f x - inner ℝ (gradient f x) v| ≤ L / 2 * ‖v‖ ^ 2 := by
  have hu := audit_smooth_descent hf x v
  have hn : ∀ x, gradient (fun y => -f y) x = -gradient f x := by
    intro x
    simp [gradient]
  have hd : Differentiable ℝ (fun y => -f y) := hf.2.1.neg
  have hl : ∀ x y, ‖gradient (fun y => -f y) y -
      gradient (fun y => -f y) x‖ ≤ L * ‖y - x‖ := by
    intro x y
    simpa only [hn, neg_sub_neg, norm_sub_rev] using hf.2.2.2 x y
  have hb := audit_smooth_descent_of_lipschitz hd hl x v
  simp only [hn, inner_neg_left] at hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 2000000 in
lemma audit_smooth_increment_bound_of_lipschitz {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hL : 0 < L) (hdiff : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖) (x v : AuditE n) :
    |f (x + v) - f x| ≤ ‖gradient f x‖ * ‖v‖ + L / 2 * ‖v‖ ^ 2 := by
  have h := audit_smooth_abs_descent_of_lipschitz hL hdiff hlip x v
  have hi := abs_real_inner_le_norm (gradient f x) v
  have ht := abs_add_le (f (x + v) - f x - inner ℝ (gradient f x) v)
    (inner ℝ (gradient f x) v)
  simp only [sub_add_cancel] at ht
  linarith

lemma audit_smooth_increment_bound {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) (x v : AuditE n) :
    |f (x + v) - f x| ≤ ‖gradient f x‖ * ‖v‖ + L / 2 * ‖v‖ ^ 2 := by
  have h := audit_smooth_abs_descent hf x v
  have hi := abs_real_inner_le_norm (gradient f x) v
  have ht := abs_add_le (f (x + v) - f x - inner ℝ (gradient f x) v)
    (inner ℝ (gradient f x) v)
  simp only [sub_add_cancel] at ht
  linarith

set_option maxHeartbeats 2000000 in
lemma audit_gaussian_integrable_smooth {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) (η : ℝ) (x : AuditE n) :
    Integrable (fun u => f (x + η • u)) (standardGaussian n) := by
  let := audit_standardGaussian_probability n
  have h1 := audit_gaussian_integrable_norm_pow n 1
  simp only [pow_one] at h1
  have h2 := audit_gaussian_integrable_norm_pow n 2
  apply (((integrable_const (μ := standardGaussian n) |f x|).add
    (h1.const_mul (‖gradient f x‖ * |η|))).add
    (h2.const_mul (L / 2 * η ^ 2))).mono' (by
      apply Continuous.aestronglyMeasurable
      have hc := hf.2.1.continuous
      fun_prop)
  filter_upwards [] with u
  have hb := audit_smooth_increment_bound hf x (η • u)
  have ht := abs_add_le (f (x + η • u) - f x) (f x)
  simp only [sub_add_cancel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hb ht
  change |f (x + η • u)| ≤ _
  dsimp only [Pi.add_apply]
  nlinarith

set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
lemma audit_gaussian_integrable_squaredDifference_of_lipschitz {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hL : 0 < L) (hdiff : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖) (η : ℝ) (x : AuditE n) :
    Integrable (fun u => (f (x + η • u) - f x) ^ 2 * ‖u‖ ^ 2)
      (standardGaussian n) := by
  have h4 := audit_gaussian_integrable_norm_pow n 4
  have h6 := audit_gaussian_integrable_norm_pow n 6
  apply ((h4.const_mul (2 * ‖gradient f x‖ ^ 2 * η ^ 2)).add
    (h6.const_mul (L ^ 2 / 2 * η ^ 4))).mono' (by
      apply Continuous.aestronglyMeasurable
      have hc := hdiff.continuous
      fun_prop)
  filter_upwards [] with u
  have hb := audit_smooth_increment_bound_of_lipschitz hL hdiff hlip x (η • u)
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hb
  have hp : 0 ≤ ‖gradient f x‖ * (|η| * ‖u‖) + L / 2 * (η ^ 2 * ‖u‖ ^ 2) := by
    have hL := hL.le
    positivity
  have hs := (sq_le_sq₀ (abs_nonneg _) hp).2 hb
  rw [sq_abs] at hs
  have ht : (f (x + η • u) - f x) ^ 2 ≤
      2 * ‖gradient f x‖ ^ 2 * η ^ 2 * ‖u‖ ^ 2 +
        L ^ 2 / 2 * η ^ 4 * ‖u‖ ^ 4 := by
    have hq := sq_nonneg (‖gradient f x‖ * (|η| * ‖u‖) -
      L / 2 * (η ^ 2 * ‖u‖ ^ 2))
    simp only [add_sq, sub_sq, mul_pow, sq_abs] at hs hq
    nlinarith [hq]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  dsimp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖u‖)]

lemma audit_gaussian_integrable_squaredDifference {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) (η : ℝ) (x : AuditE n) :
    Integrable (fun u => (f (x + η • u) - f x) ^ 2 * ‖u‖ ^ 2)
      (standardGaussian n) := by
  have h4 := audit_gaussian_integrable_norm_pow n 4
  have h6 := audit_gaussian_integrable_norm_pow n 6
  apply ((h4.const_mul (2 * ‖gradient f x‖ ^ 2 * η ^ 2)).add
    (h6.const_mul (L ^ 2 / 2 * η ^ 4))).mono' (by
      apply Continuous.aestronglyMeasurable
      have hc := hf.2.1.continuous
      fun_prop)
  filter_upwards [] with u
  have hb := audit_smooth_increment_bound hf x (η • u)
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hb
  have hp : 0 ≤ ‖gradient f x‖ * (|η| * ‖u‖) + L / 2 * (η ^ 2 * ‖u‖ ^ 2) := by
    have hL := hf.1.le
    positivity
  have hs := (sq_le_sq₀ (abs_nonneg _) hp).2 hb
  rw [sq_abs] at hs
  have ht : (f (x + η • u) - f x) ^ 2 ≤
      2 * ‖gradient f x‖ ^ 2 * η ^ 2 * ‖u‖ ^ 2 +
        L ^ 2 / 2 * η ^ 4 * ‖u‖ ^ 4 := by
    have hq := sq_nonneg (‖gradient f x‖ * (|η| * ‖u‖) -
      L / 2 * (η ^ 2 * ‖u‖ ^ 2))
    simp only [add_sq, sub_sq, mul_pow, sq_abs] at hs hq
    nlinarith [hq]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  dsimp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖u‖)]

set_option maxHeartbeats 2000000 in
lemma audit_gaussian_integrable_finiteDifference {n : ℕ} {f : AuditE n → ℝ} {L η : ℝ}
    (hf : SmoothObjective f L) (hη : 0 < η) (x : AuditE n) :
    Integrable (fun u => ((f (x + η • u) - f x) / η) • u)
      (standardGaussian n) := by
  have h2 := audit_gaussian_integrable_norm_pow n 2
  have h3 := audit_gaussian_integrable_norm_pow n 3
  apply ((h2.const_mul ‖gradient f x‖).add
    (h3.const_mul (L / 2 * η))).mono' (by
      apply Continuous.aestronglyMeasurable
      have hc := hf.2.1.continuous
      fun_prop)
  filter_upwards [] with u
  have hb := audit_smooth_increment_bound hf x (η • u)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow] at hb
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hη]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hη).2
  dsimp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_right hb (norm_nonneg u)]

set_option maxHeartbeats 2000000 in
lemma audit_gaussian_integrable_gradient {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) (η : ℝ) (x : AuditE n) :
    Integrable (fun u => gradient f (x + η • u)) (standardGaussian n) := by
  let := audit_standardGaussian_probability n
  have h1 := audit_gaussian_integrable_norm_pow n 1
  simp only [pow_one] at h1
  apply ((integrable_const (μ := standardGaussian n) ‖gradient f x‖).add (h1.const_mul (L * |η|))).mono'
    (by
      apply Continuous.aestronglyMeasurable
      have hc := audit_gradient_continuous hf
      fun_prop)
  filter_upwards [] with u
  have hl := hf.2.2.2 x (x + η • u)
  have ht := norm_add_le (gradient f (x + η • u) - gradient f x) (gradient f x)
  simp only [sub_add_cancel, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at ht hl
  dsimp only [Pi.add_apply]
  nlinarith

set_option maxHeartbeats 2000000 in
lemma audit_gaussian_hasGradientAt {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) (η : ℝ) (x : AuditE n) :
    HasGradientAt (gaussianSmooth f η)
      (∫ u, gradient f (x + η • u) ∂standardGaussian n) x := by
  let := audit_standardGaussian_probability n
  let T := InnerProductSpace.toDual ℝ (AuditE n)
  let F' : AuditE n → AuditE n → (AuditE n →L[ℝ] ℝ) :=
    fun y u => T (gradient f (y + η • u))
  have hc := audit_gradient_continuous hf
  have hgi := audit_gaussian_integrable_gradient hf η x
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := standardGaussian n) (F := fun y u => f (y + η • u)) (F' := F')
    (s := Metric.ball x 1) (bound := fun u => ‖gradient f (x + η • u)‖ + L)
    (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1))
    (by
      filter_upwards [] with y
      apply Continuous.aestronglyMeasurable
      have hc := hf.2.1.continuous
      fun_prop)
    (audit_gaussian_integrable_smooth hf η x)
    (by
      apply Continuous.aestronglyMeasurable
      dsimp [F']
      fun_prop)
    (by
      filter_upwards [] with u y hy
      dsimp [F']
      rw [T.norm_map]
      have hl := hf.2.2.2 (x + η • u) (y + η • u)
      have ht := norm_add_le
        (gradient f (y + η • u) - gradient f (x + η • u))
        (gradient f (x + η • u))
      simp only [add_sub_add_right_eq_sub, sub_add_cancel] at hl ht
      have hy' : ‖y - x‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
      nlinarith [hf.1])
    (hgi.norm.add (integrable_const L))
    (by
      filter_upwards [] with u y hy
      have h := (hf.2.1 (y + η • u)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).add_const (η • u))
      simpa only [ContinuousLinearMap.comp_id, ← toDual_gradient,
        Function.comp_def, id_eq] using h)
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt (fun y => ∫ u, f (y + η • u) ∂standardGaussian n)
    (T (∫ u, gradient f (x + η • u) ∂standardGaussian n)) x
  have he : (∫ u, F' x u ∂standardGaussian n) =
      T (∫ u, gradient f (x + η • u) ∂standardGaussian n) :=
    T.toContinuousLinearEquiv.integral_comp_comm _
  rw [he] at hd
  exact hd

lemma audit_gaussian_mean_zero (n : ℕ) :
    (∫ u : AuditE n, u ∂standardGaussian n) = 0 := by
  let := audit_standardGaussian_probability n
  have hi := (audit_gaussian_memLp n 1 (by simp)).integrable le_rfl
  ext i
  rw [eval_integral_piLp (fun i => hi.eval_piLp i)]
  unfold standardGaussian
  rw [integral_map (audit_standardGaussian_map_measurable n).aemeasurable (by fun_prop)]
  change (∫ u : Fin n → ℝ, u i ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) = 0
  rw [integral_eval]
  simpa only [pow_one] using audit_gaussian_moments.2.2.2.1

lemma audit_gaussian_inner_mean_zero {n : ℕ} (g : AuditE n) :
    (∫ u, inner ℝ g u ∂standardGaussian n) = 0 := by
  let := audit_standardGaussian_probability n
  rw [integral_inner ((audit_gaussian_memLp n 1 (by simp)).integrable le_rfl),
    audit_gaussian_mean_zero, inner_zero_right]

set_option maxHeartbeats 2000000 in
lemma audit_gaussian_value_bound {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) (η : ℝ) (x : AuditE n) :
    |gaussianSmooth f η x - f x| ≤ η ^ 2 / 2 * L * n := by
  let := audit_standardGaussian_probability n
  have hfi := audit_gaussian_integrable_smooth hf η x
  have hui := (audit_gaussian_memLp n 1 (by simp)).integrable le_rfl
  have hli : Integrable (fun u => inner ℝ (gradient f x) (η • u)) (standardGaussian n) := by
    exact (innerSL ℝ (gradient f x)).integrable_comp (hui.smul η)
  have hz : (∫ u, inner ℝ (gradient f x) (η • u) ∂standardGaussian n) = 0 := by
    simp_rw [inner_smul_right]
    rw [integral_const_mul, audit_gaussian_inner_mean_zero, mul_zero]
  have he : gaussianSmooth f η x - f x =
      ∫ u, f (x + η • u) - f x - inner ℝ (gradient f x) (η • u)
        ∂standardGaussian n := by
    have h1 := integral_sub (hfi.sub (integrable_const (f x))) hli
    have h2 := integral_sub hfi (integrable_const (f x))
    simp only [Pi.sub_apply] at h1 h2
    rw [h1, h2, integral_const, hz]
    simp [gaussianSmooth]
  rw [he, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ u : AuditE n, (L / 2 * η ^ 2) * ‖u‖ ^ 2 ∂standardGaussian n := by
      apply norm_integral_le_of_norm_le
        ((audit_gaussian_integrable_norm_pow n 2).const_mul (L / 2 * η ^ 2))
      filter_upwards [] with u
      have hb := audit_smooth_abs_descent hf x (η • u)
      simpa [Real.norm_eq_abs, norm_smul, mul_pow, mul_assoc] using hb
    _ = _ := by rw [integral_const_mul, audit_gaussian_norm_second_moment]; ring

lemma audit_gaussian_gradient_formula {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) (η : ℝ) (x : AuditE n) :
    gradient (gaussianSmooth f η) x =
      ∫ u, gradient f (x + η • u) ∂standardGaussian n :=
  (audit_gaussian_hasGradientAt hf η x).gradient

lemma audit_gaussian_differentiable {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) (η : ℝ) : Differentiable ℝ (gaussianSmooth f η) :=
  fun x => (audit_gaussian_hasGradientAt hf η x).differentiableAt

lemma audit_gaussian_gradient_lipschitz {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) (η : ℝ) (x y : AuditE n) :
    ‖gradient (gaussianSmooth f η) y - gradient (gaussianSmooth f η) x‖ ≤
      L * ‖y - x‖ := by
  let := audit_standardGaussian_probability n
  rw [audit_gaussian_gradient_formula hf, audit_gaussian_gradient_formula hf]
  rw [← integral_sub (audit_gaussian_integrable_gradient hf η y)
    (audit_gaussian_integrable_gradient hf η x)]
  have hb := norm_integral_le_of_norm_le_const (μ := standardGaussian n)
    (f := fun u => gradient f (y + η • u) - gradient f (x + η • u))
    (Filter.Eventually.of_forall (fun u => by
      simpa only [add_sub_add_right_eq_sub] using hf.2.2.2 (x + η • u) (y + η • u)))
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using hb

lemma audit_gaussian_norm_first_bound (n : ℕ) :
    (∫ u : AuditE n, ‖u‖ ∂standardGaussian n) ≤ (n + 1 : ℝ) / 2 := by
  let := audit_standardGaussian_probability n
  have h1 := audit_gaussian_integrable_norm_pow n 1
  simp only [pow_one] at h1
  have h2 := audit_gaussian_integrable_norm_pow n 2
  have hb := integral_mono h1 ((h2.add (integrable_const 1)).div_const 2)
    (fun u => show ‖u‖ ≤ (‖u‖ ^ 2 + 1) / 2 by nlinarith [sq_nonneg (‖u‖ - 1)])
  have he : (∫ u : AuditE n, ‖u‖ ^ 2 + 1 ∂standardGaussian n) =
      (∫ u : AuditE n, ‖u‖ ^ 2 ∂standardGaussian n) + 1 := by
    simpa using integral_add h2 (integrable_const (μ := standardGaussian n) (1 : ℝ))
  simp only [integral_div, Pi.add_apply] at hb
  rw [he, audit_gaussian_norm_second_moment] at hb
  exact hb

lemma audit_gaussian_gradient_bias {n : ℕ} {f : AuditE n → ℝ} {L η : ℝ}
    (hf : SmoothObjective f L) (hη : 0 < η) (x : AuditE n) :
    ‖gradient (gaussianSmooth f η) x - gradient f x‖ ≤
      η / 2 * L * (n + 3 : ℝ) ^ (3 / 2 : ℝ) := by
  let := audit_standardGaussian_probability n
  rw [audit_gaussian_gradient_formula hf]
  have he := integral_sub (audit_gaussian_integrable_gradient hf η x)
    (integrable_const (gradient f x))
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at he
  rw [← he]
  have h1 := audit_gaussian_integrable_norm_pow n 1
  simp only [pow_one] at h1
  have hb := norm_integral_le_of_norm_le (h1.const_mul (L * η))
    (Filter.Eventually.of_forall (fun u => by
      simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hη, mul_assoc] using hf.2.2.2 x (x + η • u)))
  rw [integral_const_mul] at hb
  have hm := mul_le_mul_of_nonneg_left (audit_gaussian_norm_first_bound n)
    (mul_pos hf.1 hη).le
  have hr : (n + 1 : ℝ) ≤ (n + 3 : ℝ) ^ (3 / 2 : ℝ) := by
    have hh := Real.self_le_rpow_of_one_le (show (1 : ℝ) ≤ n + 3 by have hn := Nat.cast_nonneg (α := ℝ) n; linarith)
      (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    linarith
  have hm' := mul_le_mul_of_nonneg_left hr (show 0 ≤ η / 2 * L from mul_nonneg (div_nonneg hη.le (by norm_num)) hf.1.le)
  nlinarith


lemma audit_gaussian_integrable_density {φ : ℝ → ℝ}
    (hφ : Integrable φ (gaussianReal 0 1)) :
    Integrable (fun t => gaussianPDFReal 0 1 t * φ t) := by
  rw [gaussianReal_of_var_ne_zero _ (one_ne_zero)] at hφ
  have h := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (Filter.Eventually.of_forall
      (fun t => gaussianPDF_lt_top (μ := 0) (v := 1) (x := t)))).1 hφ
  simpa only [toReal_gaussianPDF, smul_eq_mul] using h

lemma audit_gaussian_density_hasDerivAt (t : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t := by
  have he := ((((hasDerivAt_id t).pow 2).neg).div_const 2).exp
  rw [gaussianPDFReal_def]
  convert he.const_mul (1 / Real.sqrt (2 * Real.pi)) using 1 <;>
    simp [Pi.pow_apply, Pi.neg_apply]; ring

lemma audit_gaussian_stein_integrable {φ : ℝ → ℝ}
    (hd : Differentiable ℝ φ)
    (hφ : Integrable φ (gaussianReal 0 1))
    (htφ : Integrable (fun t => t * φ t) (gaussianReal 0 1))
    (hφ' : Integrable (deriv φ) (gaussianReal 0 1)) :
    (∫ t : ℝ, t * φ t ∂gaussianReal 0 1) =
      ∫ t : ℝ, deriv φ t ∂gaussianReal 0 1 := by
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := φ) (v := gaussianPDFReal 0 1) (u' := deriv φ)
    (v' := fun t => -t * gaussianPDFReal 0 1 t)
    (fun t _ => (hd t).hasDerivAt)
    (fun t _ => audit_gaussian_density_hasDerivAt t)
    (by convert (audit_gaussian_integrable_density htφ).neg using 1; ext t; simp; ring)
    (by convert audit_gaussian_integrable_density hφ' using 1; ext t; simp; ring)
    (by convert audit_gaussian_integrable_density hφ using 1; ext t; simp; ring)
  rw [integral_gaussianReal_eq_integral_smul (by simp : (1 : NNReal) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by simp : (1 : NNReal) ≠ 0)]
  simp only [smul_eq_mul] at *
  have he : (fun t => φ t * (-t * gaussianPDFReal 0 1 t)) =
      fun t => -(gaussianPDFReal 0 1 t * (t * φ t)) := by funext t; ring
  rw [he, integral_neg] at hi
  have hc : (fun t => deriv φ t * gaussianPDFReal 0 1 t) =
      fun t => gaussianPDFReal 0 1 t * deriv φ t := by funext t; ring
  rw [hc] at hi
  linarith

lemma audit_gaussian_stein_pi {n : ℕ} (i : Fin n)
    (F D : (Fin n → ℝ) → ℝ)
    (hd : ∀ u : Fin n → ℝ, ∀ t : ℝ,
      HasDerivAt (fun s => F (Function.update u i s)) (D (Function.update u i t)) t)
    (hF : Integrable F (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
    (hUF : Integrable (fun u => u i * F u) (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
    (hD : Integrable D (Measure.pi (fun _ : Fin n => gaussianReal 0 1))) :
    (∫ u, u i * F u ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
      ∫ u, D u ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    have hp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => gaussianReal 0 1) i).symm
    have hFe := hp.integrable_comp_of_integrable hF
    have hUFe := hp.integrable_comp_of_integrable hUF
    have hDe := hp.integrable_comp_of_integrable hD
    dsimp only [Function.comp_def] at hFe hUFe hDe
    rw [← hp.integral_comp' (fun u => u i * F u), ← hp.integral_comp' D,
      integral_prod_symm _ hUFe, integral_prod_symm _ hDe]
    apply integral_congr_ae
    filter_upwards [hFe.prod_left_ae, hUFe.prod_left_ae, hDe.prod_left_ae] with v hvF hvUF hvD
    have he (t : ℝ) : e.symm (t, v) = Function.update (e.symm (0, v)) i t := by
      ext j
      by_cases hj : j = i
      · subst j; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hdt (t : ℝ) : HasDerivAt (fun s => F (e.symm (s, v))) (D (e.symm (t, v))) t := by
      convert hd (e.symm (0, v)) t using 1
      · exact funext (fun s => congrArg F (he s))
      · exact congrArg D (he t)
    have hder : deriv (fun s => F (e.symm (s, v))) = fun t => D (e.symm (t, v)) :=
      funext (fun t => (hdt t).deriv)
    have hh := audit_gaussian_stein_integrable
      (fun t => (hdt t).differentiableAt) hvF
      (by simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hvUF)
      (by rw [hder]; exact hvD)
    rw [hder] at hh
    simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hh

set_option maxHeartbeats 2000000 in
lemma audit_gaussian_finite_difference_identity {n : ℕ} {f : AuditE n → ℝ} {L η : ℝ}
    (hf : SmoothObjective f L) (hη : 0 < η) (x : AuditE n) :
    gradient (gaussianSmooth f η) x =
      ∫ u, ((f (x + η • u) - f x) / η) • u ∂standardGaussian n := by
  let := audit_standardGaussian_probability n
  have hg := audit_gaussian_integrable_gradient hf η x
  have hv := audit_gaussian_integrable_finiteDifference hf hη x
  rw [audit_gaussian_gradient_formula hf]
  ext i
  rw [eval_integral_piLp (fun j => hg.eval_piLp j),
    eval_integral_piLp (fun j => hv.eval_piLp j)]
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hF := (audit_gaussian_integrable_smooth hf η x).sub (integrable_const (f x))
  have hUF : Integrable (fun u : AuditE n => u i * (f (x + η • u) - f x))
      (standardGaussian n) := by
    convert (hv.eval_piLp i).const_mul η using 1
    ext u
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
  have hD := (hg.eval_piLp i).const_mul η
  have hs := audit_gaussian_stein_pi i
    (fun u => f (x + η • e u) - f x)
    (fun u => η * (gradient f (x + η • e u)) i)
    (by
      intro u t
      have hu := e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update u i t)
      have ht := ((hf.2.1 (x + η • e (Function.update u i t))).hasFDerivAt.comp_hasDerivAt t
        ((hu.const_smul η).const_add x)).sub_const (f x)
      have hes : e (Pi.single i (1 : ℝ)) = EuclideanSpace.single i 1 := rfl
      simp only [Function.comp_def, Pi.smul_apply, ContinuousLinearEquiv.coe_coe, ← toDual_gradient,
        InnerProductSpace.toDual_apply_apply, inner_smul_right, hes,
        EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
        star_trivial] at ht
      exact ht)
    (hF.comp_aemeasurable (audit_standardGaussian_map_measurable n).aemeasurable)
    (hUF.comp_aemeasurable (audit_standardGaussian_map_measurable n).aemeasurable)
    (hD.comp_aemeasurable (audit_standardGaussian_map_measurable n).aemeasurable)
  have hs' : (∫ u : AuditE n, u i * (f (x + η • u) - f x) ∂standardGaussian n) =
      ∫ u : AuditE n, η * (gradient f (x + η • u)) i ∂standardGaussian n := by
    unfold standardGaussian
    rw [integral_map (audit_standardGaussian_map_measurable n).aemeasurable
      hUF.aestronglyMeasurable, integral_map (audit_standardGaussian_map_measurable n).aemeasurable
      hD.aestronglyMeasurable]
    exact hs
  rw [integral_const_mul] at hs'
  have he : (fun u : AuditE n => (((f (x + η • u) - f x) / η) • u) i) =
      fun u => (u i * (f (x + η • u) - f x)) / η := by
    ext u
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [he, integral_div, hs']
  field_simp

lemma audit_gaussian_pi_integrable_radial (n k : ℕ) :
    Integrable (fun u : Fin n → ℝ =>
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ^ k)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
  (audit_gaussian_integrable_norm_pow n k).comp_aemeasurable
    (audit_standardGaussian_map_measurable n).aemeasurable

lemma audit_gaussian_pi_integrable_monomial {n : ℕ} (i : Fin n) (a b : ℕ) :
    Integrable (fun u : Fin n → ℝ => u i ^ a *
      (‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ^ 2) ^ b)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
  apply (audit_gaussian_pi_integrable_radial n (a + 2 * b)).mono' (by fun_prop)
  filter_upwards [] with u
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_pow,
    abs_of_nonneg (norm_nonneg _), pow_add, pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le _ i)

lemma audit_gaussian_pi_radial_hasDerivAt {n : ℕ} (i : Fin n)
    (u : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
      (Function.update u i s)‖ ^ 2) (2 * t) t := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hu := e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update u i t)
  have hh := hu.inner ℝ hu
  have hes : e (Pi.single i (1 : ℝ)) = EuclideanSpace.single i 1 := rfl
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, hes, real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    one_mul, starRingEnd_apply, star_trivial] at hh
  convert hh using 1; simp [e]; ring

set_option maxHeartbeats 200000 in
lemma audit_gaussian_pi_radial_recurrence (n k : ℕ) :
    (∫ u : Fin n → ℝ, (‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ^ 2) ^ (k + 2)
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
    (n + 2 * (k + 1) : ℝ) *
      ∫ u : Fin n → ℝ, (‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ^ 2) ^ (k + 1)
        ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  let S := fun u : Fin n → ℝ => ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ^ 2
  let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have hr (b : ℕ) : Integrable (fun u => S u ^ b) μ := by
    simpa only [S, ← pow_mul] using audit_gaussian_pi_integrable_radial n (2 * b)
  have hm (i : Fin n) (a b : ℕ) : Integrable (fun u => u i ^ a * S u ^ b) μ :=
    audit_gaussian_pi_integrable_monomial i a b
  have hs (i : Fin n) :
      (∫ u, u i ^ 2 * S u ^ (k + 1) ∂μ) =
      (∫ u, S u ^ (k + 1) ∂μ) +
        2 * (k + 1 : ℝ) * (∫ u, u i ^ 2 * S u ^ k ∂μ) := by
    have hFi : Integrable (fun u => u i * S u ^ (k + 1)) μ := by
      simpa only [pow_one] using hm i 1 (k + 1)
    have hUFi : Integrable (fun u => u i * (u i * S u ^ (k + 1))) μ := by
      convert hm i 2 (k + 1) using 1; ext u; ring
    have hDi : Integrable (fun u => S u ^ (k + 1) + 2 * (k + 1 : ℝ) * (u i ^ 2 * S u ^ k)) μ :=
      (hr (k + 1)).add ((hm i 2 k).const_mul (2 * (k + 1 : ℝ)))
    have h := audit_gaussian_stein_pi i (fun u => u i * S u ^ (k + 1))
      (fun u => S u ^ (k + 1) + 2 * (k + 1 : ℝ) * (u i ^ 2 * S u ^ k))
      (by
        intro u t
        have hd := (hasDerivAt_id t).mul ((audit_gaussian_pi_radial_hasDerivAt i u t).pow (k + 1))
        convert hd using 1
        · ext s; simp [S]
        · simp [S, Nat.cast_add, Nat.cast_one]; ring)
      hFi hUFi hDi
    convert h.trans (integral_add (hr (k + 1)) ((hm i 2 k).const_mul (2 * (k + 1 : ℝ)))) using 1
    · congr 1; ext u; ring
    · rw [integral_const_mul]
  have hsum (b : ℕ) : (∑ i : Fin n, ∫ u, u i ^ 2 * S u ^ b ∂μ) =
      ∫ u, S u ^ (b + 1) ∂μ := by
    rw [← integral_finsetSum Finset.univ (fun i _ => hm i 2 b)]
    congr 1
    ext u
    rw [← Finset.sum_mul]
    have hS : (∑ i : Fin n, u i ^ 2) = S u := by
      exact (EuclideanSpace.real_norm_sq_eq _).symm
    rw [hS]
    ring
  have hh := congrArg (fun h : Fin n → ℝ => ∑ i, h i) (funext hs)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hh
  rw [hsum (k + 1), hsum k] at hh
  change (∫ u, S u ^ (k + 2) ∂μ) = _
  convert hh using 1; ring

lemma audit_gaussian_norm_sixth_moment (n : ℕ) :
    (∫ u : AuditE n, ‖u‖ ^ 6 ∂standardGaussian n) =
      (n : ℝ) * (n + 2) * (n + 4) := by
  have h4 := audit_gaussian_pi_radial_recurrence n 0
  have h6 := audit_gaussian_pi_radial_recurrence n 1
  have h2 := audit_gaussian_norm_second_moment n
  unfold standardGaussian at *
  rw [integral_map (audit_standardGaussian_map_measurable n).aemeasurable (by fun_prop)] at h2 ⊢
  norm_num only [Nat.cast_zero, Nat.cast_one, zero_add, one_add_one_eq_two,
    pow_one, mul_one, ← pow_mul, Nat.reduceAdd, Nat.reduceMul] at h4 h6
  rw [h6, h4, h2]
  ring

lemma audit_gaussian_pi_integrable_inner_monomial {n : ℕ} (g : AuditE n)
    (i : Fin n) (a b c : ℕ) :
    Integrable (fun u : Fin n → ℝ => u i ^ a *
      (inner ℝ g ((EuclideanSpace.equiv (Fin n) ℝ).symm u)) ^ b *
      (‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ^ 2) ^ c)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
  apply ((audit_gaussian_pi_integrable_radial n (a + b + 2 * c)).const_mul (‖g‖ ^ b)).mono'
    (by fun_prop)
  filter_upwards [] with u
  have hi := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin n) ℝ).symm u) i
  change |u i| ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ at hi
  have hg := abs_real_inner_le_norm g ((EuclideanSpace.equiv (Fin n) ℝ).symm u)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow,
    abs_of_nonneg (norm_nonneg _)]
  calc
    _ ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ^ a *
        (‖g‖ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖) ^ b *
        (‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ^ 2) ^ c := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hi a)
          (pow_le_pow_left₀ (abs_nonneg _) hg b) (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow, pow_add, pow_add, pow_mul]; ring

lemma audit_gaussian_pi_inner_hasDerivAt {n : ℕ} (g : AuditE n) (i : Fin n)
    (u : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => inner ℝ g ((EuclideanSpace.equiv (Fin n) ℝ).symm
      (Function.update u i s))) (g i) t := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hu := e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update u i t)
  have hh := (hasDerivAt_const t g).inner ℝ hu
  have hes : e (Pi.single i (1 : ℝ)) = EuclideanSpace.single i 1 := rfl
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, hes,
    inner_zero_left, inner_zero_right, zero_add, add_zero, EuclideanSpace.inner_single_right,
    one_mul, starRingEnd_apply, star_trivial] using hh

set_option maxHeartbeats 2000000 in
lemma audit_gaussian_inner_sq_norm_sq_moment {n : ℕ} (g : AuditE n) :
    (∫ u : AuditE n, (inner ℝ g u) ^ 2 * ‖u‖ ^ 2 ∂standardGaussian n) =
      (n + 2 : ℝ) * ‖g‖ ^ 2 := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let S := fun u : Fin n → ℝ => ‖e u‖ ^ 2
  let B := fun u : Fin n → ℝ => inner ℝ g (e u)
  let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have hm (i : Fin n) (a b c : ℕ) :
      Integrable (fun u => u i ^ a * B u ^ b * S u ^ c) μ :=
    audit_gaussian_pi_integrable_inner_monomial g i a b c
  have hr : Integrable S μ := audit_gaussian_pi_integrable_radial n 2
  have hU (i : Fin n) : Integrable (fun u => u i * B u) μ := by simpa using hm i 1 1 0
  have hUS (i : Fin n) : Integrable (fun u => u i * (B u * S u)) μ := by
    simpa only [pow_one, mul_assoc] using hm i 1 1 1
  have h0 (i : Fin n) : (∫ u, u i * B u ∂μ) = g i := by
    have h := audit_gaussian_stein_pi i B (fun _ => g i)
      (by intro u t; simpa [B, e] using audit_gaussian_pi_inner_hasDerivAt g i u t)
      (by simpa using hm i 0 1 0) (by simpa using hm i 1 1 0) (integrable_const _)
    simpa [μ] using h
  have h1 (i : Fin n) : (∫ u, u i * (B u * S u) ∂μ) =
      g i * (∫ u, S u ∂μ) + 2 * g i := by
    have h := audit_gaussian_stein_pi i (fun u => B u * S u)
      (fun u => g i * S u + 2 * (u i * B u))
      (by
        intro u t
        have hd := (audit_gaussian_pi_inner_hasDerivAt g i u t).mul
          (audit_gaussian_pi_radial_hasDerivAt i u t)
        convert hd using 1; simp [B, S, e]; ring)
      (by simpa using hm i 0 1 1)
      (by simpa only [pow_one, mul_assoc] using hm i 1 1 1)
      ((hr.const_mul (g i)).add ((hU i).const_mul 2))
    rw [integral_add (hr.const_mul (g i)) ((hU i).const_mul 2),
      integral_const_mul, integral_const_mul, h0] at h
    exact h
  have hB (u : Fin n → ℝ) : B u = ∑ i : Fin n, g i * u i := by
    simp [B, e, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hsum : (∫ u, B u ^ 2 * S u ∂μ) =
      ∑ i : Fin n, g i * (∫ u, u i * (B u * S u) ∂μ) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum Finset.univ (fun i _ =>
      (hUS i).const_mul (g i))]
    congr 1
    ext u
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [← hB]
    ring
  have hS : (∫ u, S u ∂μ) = n := by
    have h := audit_gaussian_norm_second_moment n
    unfold standardGaussian at h
    rw [integral_map (audit_standardGaussian_map_measurable n).aemeasurable (by fun_prop)] at h
    exact h
  unfold standardGaussian
  rw [integral_map (audit_standardGaussian_map_measurable n).aemeasurable (by fun_prop)]
  change (∫ u, B u ^ 2 * S u ∂μ) = _
  rw [hsum]
  calc
    _ = ∑ i : Fin n, g i ^ 2 * (n + 2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h1, hS]
      ring
    _ = _ := by rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]; ring

lemma audit_gaussian_integrable_inner_sq_norm_sq {n : ℕ} (g : AuditE n) :
    Integrable (fun u : AuditE n => (inner ℝ g u) ^ 2 * ‖u‖ ^ 2) (standardGaussian n) := by
  apply ((audit_gaussian_integrable_norm_pow n 4).const_mul (‖g‖ ^ 2)).mono' (by fun_prop)
  filter_upwards [] with u
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have h := (sq_le_sq₀ (abs_nonneg (inner ℝ g u)) (mul_nonneg (norm_nonneg g) (norm_nonneg u))).2
    (abs_real_inner_le_norm g u)
  rw [sq_abs, mul_pow] at h
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖u‖)]

set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
lemma audit_gaussian_finite_difference_second_bound_of_lipschitz {n : ℕ} {f : AuditE n → ℝ} {L η : ℝ}
    (hL : 0 < L) (hdiff : Differentiable ℝ f)
    (hlip : ∀ x y, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖) (hη : 0 < η) (x : AuditE n) :
    (1 / η ^ 2) * (∫ u, (f (x + η • u) - f x) ^ 2 * ‖u‖ ^ 2 ∂standardGaussian n) ≤
      η ^ 2 / 2 * L ^ 2 * (n + 6 : ℝ) ^ 3 + 2 * (n + 4) * ‖gradient f x‖ ^ 2 := by
  have h6 := audit_gaussian_integrable_norm_pow n 6
  have hg := audit_gaussian_integrable_inner_sq_norm_sq (gradient f x)
  have hfi := audit_gaussian_integrable_squaredDifference_of_lipschitz hL hdiff hlip η x
  have hLnonneg := hL.le
  have hp (u : AuditE n) : (f (x + η • u) - f x) ^ 2 * ‖u‖ ^ 2 ≤
      (L ^ 2 / 2 * η ^ 4) * ‖u‖ ^ 6 +
        (2 * η ^ 2) * ((inner ℝ (gradient f x) u) ^ 2 * ‖u‖ ^ 2) := by
    have hd := audit_smooth_abs_descent_of_lipschitz hL hdiff hlip x (η • u)
    simp only [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hd
    have hq := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ L / 2 * (η ^ 2 * ‖u‖ ^ 2) by positivity)).2 hd
    rw [sq_abs] at hq
    have ht : (f (x + η • u) - f x) ^ 2 ≤
        (L ^ 2 / 2 * η ^ 4) * ‖u‖ ^ 4 + 2 * η ^ 2 * (inner ℝ (gradient f x) u) ^ 2 := by
      nlinarith [sq_nonneg (f (x + η • u) - f x - 2 * η * inner ℝ (gradient f x) u)]
    calc
      _ ≤ ((L ^ 2 / 2 * η ^ 4) * ‖u‖ ^ 4 +
          2 * η ^ 2 * (inner ℝ (gradient f x) u) ^ 2) * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ht (sq_nonneg ‖u‖)
      _ = _ := by ring
  have hb := integral_mono hfi
    ((h6.const_mul (L ^ 2 / 2 * η ^ 4)).add (hg.const_mul (2 * η ^ 2))) hp
  simp only [Pi.add_apply] at hb
  rw [integral_add (h6.const_mul (L ^ 2 / 2 * η ^ 4)) (hg.const_mul (2 * η ^ 2)),
    integral_const_mul, integral_const_mul, audit_gaussian_norm_sixth_moment,
    audit_gaussian_inner_sq_norm_sq_moment] at hb
  have hb' := mul_le_mul_of_nonneg_left hb (one_div_nonneg.mpr (sq_nonneg η))
  have he : 1 / η ^ 2 * ((L ^ 2 / 2 * η ^ 4) * ((n : ℝ) * (n + 2) * (n + 4)) +
      (2 * η ^ 2) * ((n + 2) * ‖gradient f x‖ ^ 2)) =
      (η ^ 2 / 2 * L ^ 2) * ((n : ℝ) * (n + 2) * (n + 4)) +
        2 * (n + 2) * ‖gradient f x‖ ^ 2 := by field_simp
  rw [he] at hb'
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hn6 : (n : ℝ) * (n + 2) * (n + 4) ≤ (n + 6 : ℝ) ^ 3 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have hb6 := mul_le_mul_of_nonneg_left hn6 (show 0 ≤ η ^ 2 / 2 * L ^ 2 by positivity)
  nlinarith [sq_nonneg ‖gradient f x‖]

lemma audit_gaussian_finite_difference_second_bound {n : ℕ} {f : AuditE n → ℝ} {L η : ℝ}
    (hf : SmoothObjective f L) (hη : 0 < η) (x : AuditE n) :
    (1 / η ^ 2) * (∫ u, (f (x + η • u) - f x) ^ 2 * ‖u‖ ^ 2 ∂standardGaussian n) ≤
      η ^ 2 / 2 * L ^ 2 * (n + 6 : ℝ) ^ 3 + 2 * (n + 4) * ‖gradient f x‖ ^ 2 := by
  have h6 := audit_gaussian_integrable_norm_pow n 6
  have hg := audit_gaussian_integrable_inner_sq_norm_sq (gradient f x)
  have hfi := audit_gaussian_integrable_squaredDifference hf η x
  have hL := hf.1.le
  have hp (u : AuditE n) : (f (x + η • u) - f x) ^ 2 * ‖u‖ ^ 2 ≤
      (L ^ 2 / 2 * η ^ 4) * ‖u‖ ^ 6 +
        (2 * η ^ 2) * ((inner ℝ (gradient f x) u) ^ 2 * ‖u‖ ^ 2) := by
    have hd := audit_smooth_abs_descent hf x (η • u)
    simp only [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hd
    have hq := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ L / 2 * (η ^ 2 * ‖u‖ ^ 2) by positivity)).2 hd
    rw [sq_abs] at hq
    have ht : (f (x + η • u) - f x) ^ 2 ≤
        (L ^ 2 / 2 * η ^ 4) * ‖u‖ ^ 4 + 2 * η ^ 2 * (inner ℝ (gradient f x) u) ^ 2 := by
      nlinarith [sq_nonneg (f (x + η • u) - f x - 2 * η * inner ℝ (gradient f x) u)]
    calc
      _ ≤ ((L ^ 2 / 2 * η ^ 4) * ‖u‖ ^ 4 +
          2 * η ^ 2 * (inner ℝ (gradient f x) u) ^ 2) * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ht (sq_nonneg ‖u‖)
      _ = _ := by ring
  have hb := integral_mono hfi
    ((h6.const_mul (L ^ 2 / 2 * η ^ 4)).add (hg.const_mul (2 * η ^ 2))) hp
  simp only [Pi.add_apply] at hb
  rw [integral_add (h6.const_mul (L ^ 2 / 2 * η ^ 4)) (hg.const_mul (2 * η ^ 2)),
    integral_const_mul, integral_const_mul, audit_gaussian_norm_sixth_moment,
    audit_gaussian_inner_sq_norm_sq_moment] at hb
  have hb' := mul_le_mul_of_nonneg_left hb (one_div_nonneg.mpr (sq_nonneg η))
  have he : 1 / η ^ 2 * ((L ^ 2 / 2 * η ^ 4) * ((n : ℝ) * (n + 2) * (n + 4)) +
      (2 * η ^ 2) * ((n + 2) * ‖gradient f x‖ ^ 2)) =
      (η ^ 2 / 2 * L ^ 2) * ((n : ℝ) * (n + 2) * (n + 4)) +
        2 * (n + 2) * ‖gradient f x‖ ^ 2 := by field_simp
  rw [he] at hb'
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hn6 : (n : ℝ) * (n + 2) * (n + 4) ≤ (n + 6 : ℝ) ^ 3 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have hb6 := mul_le_mul_of_nonneg_left hn6 (show 0 ≤ η ^ 2 / 2 * L ^ 2 by positivity)
  nlinarith [sq_nonneg ‖gradient f x‖]

theorem prove_claim_5 : claim_5 := by
  intro n hn f L η hf hη
  refine ⟨audit_gaussian_integrable_smooth hf η, audit_gaussian_differentiable hf η,
    ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨audit_gaussian_integrable_finiteDifference hf hη x,
      audit_gaussian_finite_difference_identity hf hη x⟩
  · exact ⟨L, hf.1.le, le_rfl, audit_gaussian_gradient_lipschitz hf η⟩
  · intro x
    exact ⟨audit_gaussian_value_bound hf η x, audit_gaussian_gradient_bias hf hη x⟩
  · intro x
    exact ⟨audit_gaussian_integrable_squaredDifference hf η x,
      audit_gaussian_finite_difference_second_bound hf hη x⟩

lemma audit_initialRadius_le_distance {n : ℕ} {f : AuditE n → ℝ} {L : ℝ}
    (hf : SmoothObjective f L) {xs : AuditE n} (hx : IsMinOn f Set.univ xs)
    (x : AuditE n) : initialRadius f L x ≤ ‖x - xs‖ := by
  have hd := audit_smooth_descent hf xs (x - xs)
  rw [add_sub_cancel, audit_minimizer_gradient_zero hx] at hd
  simp only [inner_zero_left, add_zero] at hd
  have hs := initialRadius_sq hf x
  rw [audit_minimum_optimum hf hx] at hs
  have he : 2 * (f x - f xs) = L * initialRadius f L x ^ 2 := by
    rw [hs]; field_simp [hf.1.ne']
  have hl := hf.1
  have hsq : initialRadius f L x ^ 2 ≤ ‖x - xs‖ ^ 2 := by nlinarith
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1 hsq

lemma zeroStep_bounds {n N : ℕ} {L σ D : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hD : 0 < D) (hN : 0 < N) :
    0 < zeroStep n L σ D N ∧
    zeroStep n L σ D N ≤ 1 / (4 * L * (n + 4)) ∧
    zeroStep n L σ D N ≤ D / (σ * Real.sqrt (n + 4) * Real.sqrt N) := by
  have ha : (0 : ℝ) < n + 4 := by positivity
  have hs := Real.sqrt_pos.2 ha
  have ht := Real.sqrt_pos.2 (Nat.cast_pos.2 hN : (0 : ℝ) < N)
  have hs2 := Real.sq_sqrt ha.le
  have hp : 0 < zeroStep n L σ D N := by
    unfold zeroStep
    exact mul_pos (div_pos zero_lt_one hs)
      (lt_min (by positivity) (by positivity))
  refine ⟨hp, ?_, ?_⟩
  · calc
      _ ≤ (1 / Real.sqrt (n + 4)) * (1 / (4 * L * Real.sqrt (n + 4))) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = _ := by field_simp; nlinarith
  · calc
      _ ≤ (1 / Real.sqrt (n + 4)) * (D / (σ * Real.sqrt N)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by ring

lemma audit_zeroStep_rate {n N : ℕ} {L σ D d c b : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hD : 0 < D) (hN : 0 < N)
    (hc : 0 ≤ c) (hb : 0 ≤ b) :
    c * d ^ 2 / (N * zeroStep n L σ D N) + b * (n + 4) * σ ^ 2 * zeroStep n L σ D N ≤
      4 * c * (n + 4) * L * d ^ 2 / N +
        (c * d ^ 2 / D + b * D) * σ * Real.sqrt (n + 4) / Real.sqrt N := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have ha : (0 : ℝ) < n + 4 := by positivity
  have hs := Real.sqrt_pos.2 ha
  have ht := Real.sqrt_pos.2 hn
  have hs2 := Real.sq_sqrt ha.le
  have ht2 := Real.sq_sqrt hn.le
  have hg := zeroStep_bounds (n := n) hL hσ hD hN
  have hinv : 1 / zeroStep n L σ D N ≤
      4 * (n + 4) * L + σ * Real.sqrt (n + 4) * Real.sqrt N / D := by
    unfold zeroStep
    rcases le_total (1 / (4 * L * Real.sqrt (n + 4))) (D / (σ * Real.sqrt N)) with h | h
    · rw [min_eq_left h]
      have he : 1 / (1 / Real.sqrt (n + 4) * (1 / (4 * L * Real.sqrt (n + 4)))) =
          4 * (n + 4) * L := by field_simp; nlinarith
      rw [he]; linarith [show 0 ≤ σ * Real.sqrt (n + 4) * Real.sqrt N / D by positivity]
    · rw [min_eq_right h]
      have he : 1 / (1 / Real.sqrt (n + 4) * (D / (σ * Real.sqrt N))) =
          σ * Real.sqrt (n + 4) * Real.sqrt N / D := by field_simp
      rw [he]; linarith [mul_pos (by positivity : (0 : ℝ) < 4 * (n + 4)) hL]
  have hd := mul_le_mul_of_nonneg_left hinv (show 0 ≤ c * d ^ 2 / N by positivity)
  have hnoise := mul_le_mul_of_nonneg_left hg.2.2
    (show 0 ≤ b * (n + 4) * σ ^ 2 by positivity)
  have he1 : c * d ^ 2 / N * (1 / zeroStep n L σ D N) =
      c * d ^ 2 / (N * zeroStep n L σ D N) := by ring
  have he2 : c * d ^ 2 / N * (4 * (n + 4) * L + σ * Real.sqrt (n + 4) * Real.sqrt N / D) =
      4 * c * (n + 4) * L * d ^ 2 / N +
        (c * d ^ 2 / D) * σ * Real.sqrt (n + 4) / Real.sqrt N := by
    field_simp; ring_nf; rw [ht2]; ring
  have he3 : b * (n + 4) * σ ^ 2 * (D / (σ * Real.sqrt (n + 4) * Real.sqrt N)) =
      b * D * σ * Real.sqrt (n + 4) / Real.sqrt N := by
    field_simp; ring_nf; rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 + n)]; ring
  rw [he1, he2] at hd
  rw [he3] at hnoise
  calc
    _ ≤ _ := add_le_add hd hnoise
    _ = _ := by ring

lemma audit_zero_smoothing_numerators {a M L g η d : ℝ}
    (ha : 4 ≤ a) (hM : 1 ≤ M) (hL : 0 < L) (hg : 0 < g)
    (hcap : 4 * L * a * g ≤ 1) (hsmall : 2 * η ^ 2 * a ^ 2 * M ≤ d ^ 2) :
    d ^ 2 + 2 * η ^ 2 * a * (1 + L * a ^ 2 * (M * (g / 4 + L * g ^ 2))) ≤
      3 / 2 * d ^ 2 ∧
    d ^ 2 + 2 * η ^ 2 * L * a * (M * (g + L * a ^ 2 * g ^ 2)) ≤
      5 / 4 * d ^ 2 := by
  have ha0 : 0 ≤ a := by linarith
  have hM0 : 0 ≤ M := by linarith
  have ht : 0 ≤ 4 * L * a * g := by positivity
  have ht2 : (4 * L * a * g) ^ 2 ≤ 1 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hcap (show 0 ≤ a ^ 2 * M / 8 by positivity)
  have h2 := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ a * M / 8 by positivity)
  have h3 : 2 * a + a ^ 2 * M / 8 + a * M / 8 ≤ a ^ 2 * M := by
    have hAM := mul_le_mul_of_nonneg_left hM ha0
    have hAA := mul_le_mul_of_nonneg_right ha (show 0 ≤ a * M by positivity)
    nlinarith
  have hn : 2 * a * (1 + L * a ^ 2 * (M * (g / 4 + L * g ^ 2))) ≤ a ^ 2 * M := by
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left hcap (show 0 ≤ M / 2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ a * M / 8 by positivity)
  have h6 : M / 2 + a * M / 8 ≤ a ^ 2 * M / 2 := by
    have hAM := mul_le_mul_of_nonneg_left ha hM0
    have hAA := mul_le_mul_of_nonneg_right ha (show 0 ≤ a * M by positivity)
    nlinarith
  have hc : 2 * L * a * (M * (g + L * a ^ 2 * g ^ 2)) ≤ a ^ 2 * M / 2 := by
    nlinarith
  have hn' := mul_le_mul_of_nonneg_left hn (sq_nonneg η)
  have hc' := mul_le_mul_of_nonneg_left hc (sq_nonneg η)
  constructor <;> nlinarith

lemma audit_zero_eta_sq {n N : ℕ} {η d : ℝ} (hN : 0 < N) (hη : 0 < η)
    (hd : 0 ≤ d) (h : η ≤ d / ((n + 4) * Real.sqrt (2 * N))) :
    2 * η ^ 2 * (n + 4) ^ 2 * N ≤ d ^ 2 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hs : 0 < Real.sqrt (2 * (N : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hh := (le_div_iff₀ (show (0 : ℝ) < (n + 4) * Real.sqrt (2 * N) by positivity)).1 h
  have hh2 := (sq_le_sq₀ (by positivity : 0 ≤ η * ((n + 4) * Real.sqrt (2 * N))) hd).2 hh
  simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * N)] at hh2
  nlinarith [hh2]

lemma constant_zero_rates {n N : ℕ} {L σ D η d : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hD : 0 < D) (hN : 0 < N)
    (hsmall : 2 * η ^ 2 * (n + 4) ^ 2 * N ≤ d ^ 2) :
    (d ^ 2 + 2 * η ^ 2 * (n + 4) *
      (1 + L * (n + 4) ^ 2 * ∑ _ : Fin N,
        (zeroStep n L σ D N / 4 + L * zeroStep n L σ D N ^ 2)) +
      2 * (n + 4) * σ ^ 2 * ∑ _ : Fin N, zeroStep n L σ D N ^ 2) /
      (∑ k : Fin N, zeroWeight n L (fun _ => zeroStep n L σ D N) k) ≤
        zeroBound n L σ D d N ∧
    (d ^ 2 + 2 * η ^ 2 * L * (n + 4) *
      (∑ _ : Fin N, (zeroStep n L σ D N + L * (n + 4) ^ 2 * zeroStep n L σ D N ^ 2)) +
      2 * (n + 4) * σ ^ 2 * ∑ _ : Fin N, zeroStep n L σ D N ^ 2) /
      (2 * ∑ k : Fin N, zeroWeight n L (fun _ => zeroStep n L σ D N) k) ≤
        5 * L * (n + 4) * d ^ 2 / N +
          2 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have ha : (0 : ℝ) < n + 4 := by positivity
  have ht : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hn
  have hg := zeroStep_bounds (n := n) hL hσ hD hN
  have hg0 := hg.1
  have hcap := (le_div_iff₀ (show (0 : ℝ) < 4 * L * (n + 4) by positivity)).1 hg.2.1
  have hcap' : 4 * L * (n + 4) * zeroStep n L σ D N ≤ 1 := by nlinarith
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnums := audit_zero_smoothing_numerators (by have h := Nat.cast_nonneg (α := ℝ) n; linarith)
    hn1 hL hg.1 hcap' hsmall
  have hden : (N : ℝ) * zeroStep n L σ D N / 2 ≤
      N * (zeroStep n L σ D N - 2 * L * (n + 4) * zeroStep n L σ D N ^ 2) := by
    have hh := mul_le_mul_of_nonneg_left hcap' (show 0 ≤ (N : ℝ) * zeroStep n L σ D N / 2 by positivity)
    nlinarith
  have hp : (0 : ℝ) < N * (zeroStep n L σ D N - 2 * L * (n + 4) * zeroStep n L σ D N ^ 2) :=
    lt_of_lt_of_le (by positivity) hden
  simp only [zeroWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor
  · calc
      _ ≤ (3 / 2 * d ^ 2 + 2 * (n + 4) * σ ^ 2 * (N * zeroStep n L σ D N ^ 2)) /
          (N * (zeroStep n L σ D N - 2 * L * (n + 4) * zeroStep n L σ D N ^ 2)) := by
        apply div_le_div_of_nonneg_right _ hp.le
        linarith [hnums.1]
      _ ≤ (3 / 2 * d ^ 2 + 2 * (n + 4) * σ ^ 2 * (N * zeroStep n L σ D N ^ 2)) /
          (N * zeroStep n L σ D N / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 3 * d ^ 2 / (N * zeroStep n L σ D N) +
          4 * (n + 4) * σ ^ 2 * zeroStep n L σ D N := by field_simp; ring
      _ ≤ 4 * 3 * (n + 4) * L * d ^ 2 / N +
          (3 * d ^ 2 / D + 4 * D) * σ * Real.sqrt (n + 4) / Real.sqrt N :=
        audit_zeroStep_rate hL hσ hD hN (by norm_num) (by norm_num)
      _ ≤ zeroBound n L σ D d N := by
        unfold zeroBound
        have hh := mul_le_mul_of_nonneg_right (show 3 * d ^ 2 / D + 4 * D ≤ 4 * (D + d ^ 2 / D) by
          have : 0 ≤ d ^ 2 / D := by positivity
          linear_combination this) (show 0 ≤ σ * Real.sqrt (n + 4) / Real.sqrt N by positivity)
        convert add_le_add_left hh (12 * (n + 4) * L * d ^ 2 / N) using 1 <;> ring
  · have hden2 : N * zeroStep n L σ D N ≤
        2 * (N * (zeroStep n L σ D N - 2 * L * (n + 4) * zeroStep n L σ D N ^ 2)) := by linarith
    calc
      _ ≤ (5 / 4 * d ^ 2 + 2 * (n + 4) * σ ^ 2 * (N * zeroStep n L σ D N ^ 2)) /
          (2 * (N * (zeroStep n L σ D N - 2 * L * (n + 4) * zeroStep n L σ D N ^ 2))) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [hnums.2]
      _ ≤ (5 / 4 * d ^ 2 + 2 * (n + 4) * σ ^ 2 * (N * zeroStep n L σ D N ^ 2)) /
          (N * zeroStep n L σ D N) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
      _ = (5 / 4) * d ^ 2 / (N * zeroStep n L σ D N) +
          2 * (n + 4) * σ ^ 2 * zeroStep n L σ D N := by field_simp
      _ ≤ 4 * (5 / 4) * (n + 4) * L * d ^ 2 / N +
          ((5 / 4) * d ^ 2 / D + 2 * D) * σ * Real.sqrt (n + 4) / Real.sqrt N :=
        audit_zeroStep_rate hL hσ hD hN (by norm_num) (by norm_num)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (show (5 / 4) * d ^ 2 / D + 2 * D ≤ 2 * (D + d ^ 2 / D) by
          have : 0 ≤ d ^ 2 / D := by positivity
          linear_combination (3 / 4) * this) (show 0 ≤ σ * Real.sqrt (n + 4) / Real.sqrt N by positivity)
        convert add_le_add_left hh (5 * L * (n + 4) * d ^ 2 / N) using 1 <;> ring

theorem claim_7_of_claim_6 (hmain : claim_6) : claim_7 := by
  intro n N hn hN Ω m μ hμ f L σ D η x₀ hf hσ hD hη heta r hi ho
  have hg := zeroStep_bounds (n := n) hf.1 hσ hD hN
  have hupper : zeroStep n L σ D N < 1 / (2 * (n + 4) * L) := by
    apply hg.2.1.trans_lt
    have hL := hf.1
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [hf.1, Nat.cast_nonneg (α := ℝ) n]
  have hr := hmain n N hn hN Ω μ f L σ η x₀ (fun _ => zeroStep n L σ D N)
    hf hσ.le hη (fun _ => ⟨hg.1, hupper⟩) r hi ho
  have hs := audit_zero_eta_sq hN hη (Real.sqrt_nonneg _) heta
  constructor
  · exact hr.1.trans (constant_zero_rates hf.1 hσ hD hN hs).1
  · intro hc xs hx hextra
    have hd := audit_initialRadius_le_distance hf hx x₀
    have hs' : 2 * η ^ 2 * (n + 4) ^ 2 * N ≤ ‖x₀ - xs‖ ^ 2 :=
      hs.trans ((sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).2 hd)
    exact (hr.2 hc xs hx).trans (constant_zero_rates hf.1 hσ hD hN hs').2

set_option maxHeartbeats 2000000 in
lemma audit_oracle_second_moment {n K : ℕ} {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : AuditE n → ℝ} {σ : ℝ}
    {history : ℕ → MeasurableSpace Ω} {X G : Fin K → Ω → AuditE n}
    (ho : OracleA1 μ f σ history X G) (k : Fin K)
    (hsub : history k.val ≤ m)
    (hg : MemLp (fun ω => gradient f (X k ω)) 2 μ)
    (had : StronglyMeasurable[history k.val] (fun ω => gradient f (X k ω))) :
    (∫ ω, ‖G k ω‖ ^ 2 ∂μ) ≤ (∫ ω, ‖gradient f (X k ω)‖ ^ 2 ∂μ) + σ ^ 2 := by
  have hz := audit_conditional_orthogonality hsub hg (ho k).1 had (ho k).2.1
  have hh := audit_integral_add_sq hg (ho k).1 hz
  simp only [Pi.sub_apply, add_sub_cancel] at hh
  rw [hh]
  exact add_le_add_right (ho k).2.2 _

lemma audit_independent_integrable {Ω A B E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → A} {W : Ω → B} (hU : Measurable U) (hW : Measurable W)
    (hi : IndepFun U W μ) (q : A × B → E) (hq : Measurable q)
    (hint : Integrable (fun ω => q (U ω, W ω)) μ) :
    Integrable (fun z : A × Ω => q (z.1, W z.2)) ((μ.map U).prod μ) := by
  have hm := hi.map_prod_eq_prod_map_map hU.aemeasurable hW.aemeasurable
  have hqi : Integrable q ((μ.map U).prod (μ.map W)) := by
    rw [← hm]
    exact (integrable_map_measure hq.aestronglyMeasurable
      (hU.prodMk hW).aemeasurable).2 hint
  have hmap := Measure.map_prod_map (μ.map U) μ measurable_id hW
  rw [Measure.map_id] at hmap
  rw [hmap] at hqi
  exact (integrable_map_measure hq.aestronglyMeasurable
    (measurable_fst.prodMk (hW.comp measurable_snd)).aemeasurable).1 hqi

lemma audit_independent_fubini {Ω A B E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → A} {W : Ω → B} (hU : Measurable U) (hW : Measurable W)
    (hi : IndepFun U W μ) (q : A × B → E) (hq : Measurable q)
    (hint : Integrable (fun ω => q (U ω, W ω)) μ) :
    (∫ ω, q (U ω, W ω) ∂μ) = ∫ ω, ∫ a, q (a, W ω) ∂μ.map U ∂μ := by
  have hm := hi.map_prod_eq_prod_map_map hU.aemeasurable hW.aemeasurable
  have hqi : Integrable q ((μ.map U).prod (μ.map W)) := by
    rw [← hm]
    exact (integrable_map_measure hq.aestronglyMeasurable
      (hU.prodMk hW).aemeasurable).2 hint
  calc
    _ = ∫ z, q z ∂μ.map (fun ω => (U ω, W ω)) :=
      (integral_map (hU.prodMk hW).aemeasurable hq.aestronglyMeasurable).symm
    _ = ∫ z, q z ∂(μ.map U).prod (μ.map W) := by rw [hm]
    _ = ∫ b, ∫ a, q (a, b) ∂μ.map U ∂μ.map W := integral_prod_symm q hqi
    _ = _ := integral_map hW.aemeasurable hqi.integral_prod_right.aestronglyMeasurable

set_option maxHeartbeats 2000000 in
lemma audit_zero_second_moment {n K : ℕ} {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : AuditE n → ℝ} {L σ η : ℝ}
    {history : ℕ → MeasurableSpace Ω} {X H : Fin K → Ω → AuditE n}
    (ho : ZeroOracle μ f L σ η history X H) (hL : 0 < L) (hη : 0 < η)
    (k : Fin K) (hsub : history k.val ≤ m)
    (hX : StronglyMeasurable[history k.val] (X k))
    (hg : MemLp (fun ω => gradient f (X k ω)) 2 μ)
    (had : StronglyMeasurable[history k.val] (fun ω => gradient f (X k ω))) :
    (∫ ω, ‖H k ω‖ ^ 2 ∂μ) ≤ η ^ 2 / 2 * L ^ 2 * (n + 6 : ℝ) ^ 3 +
      2 * (n + 4) * ((∫ ω, ‖gradient f (X k ω)‖ ^ 2 ∂μ) + σ ^ 2) := by
  rcases ho with ⟨Ξ, mΞ, ρ, F, ξ, u, hρ, hsmooth, hmean, hξ, hu, hi, hH,
    hA, hval, hF, hHlp, hshift, hGlp⟩
  letI := audit_standardGaussian_probability n
  let Z : Ω → AuditE n × Ξ := fun ω => (X k ω, ξ k ω)
  have hXm : Measurable (X k) := (hX.mono hsub).measurable
  have hZ : Measurable Z := hXm.prodMk (hξ k).1
  have hZhist : @Measurable Ω (AuditE n × Ξ)
      (history k.val ⊔ MeasurableSpace.comap (ξ k) mΞ) _ Z :=
    (hX.mono le_sup_left).measurable.prodMk
      ((show @Measurable Ω Ξ (MeasurableSpace.comap (ξ k) mΞ) mΞ (ξ k) from
        measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl)
  have hind : IndepFun (u k) Z μ :=
    indep_of_indep_of_le_right (hi k) hZhist.comap_le
  let q : AuditE n × (AuditE n × Ξ) → ℝ :=
    fun z => ‖finiteDifference F η z.2.1 z.2.2 z.1‖ ^ 2
  have hq : Measurable q := by
    dsimp [q, finiteDifference]
    exact (((hF.comp ((measurable_snd.fst.add
      (measurable_fst.const_smul η)).prodMk measurable_snd.snd)).sub
        (hF.comp (measurable_snd.fst.prodMk measurable_snd.snd))).div_const η |>.smul
          measurable_fst).norm.pow_const 2
  have hqi : Integrable (fun ω => q (u k ω, Z ω)) μ := by
    simpa only [q, Z, ← hH] using
      (memLp_two_iff_integrable_sq_norm (hHlp k).aestronglyMeasurable).1 (hHlp k)
  have he := audit_independent_fubini (hu k).1 hZ hind q hq hqi
  rw [(hu k).2.1] at he
  have hs : ∀ᵐ ω ∂μ, Differentiable ℝ (fun a => F a (ξ k ω)) ∧
      ∀ x y, ‖gradient (fun a => F a (ξ k ω)) y -
        gradient (fun a => F a (ξ k ω)) x‖ ≤ L * ‖y-x‖ := by
    have hh := hsmooth k
    rw [← (hξ k).2.1] at hh
    exact ae_of_ae_map (hξ k).1.aemeasurable hh
  have hpoint : ∀ᵐ ω ∂μ, (∫ a, q (a, Z ω) ∂standardGaussian n) ≤
      η ^ 2 / 2 * L ^ 2 * (n + 6 : ℝ) ^ 3 +
        2 * (n + 4) * ‖gradient (fun a => F a (ξ k ω)) (X k ω)‖ ^ 2 := by
    filter_upwards [hs] with ω hω
    convert audit_gaussian_finite_difference_second_bound_of_lipschitz
      hL hω.1 hω.2 hη (X k ω) using 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with a
    simp only [q, Z, finiteDifference, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      div_pow]
    ring
  have hb := audit_oracle_second_moment hA k hsub hg had
  have hgi := (memLp_two_iff_integrable_sq_norm (hGlp k).aestronglyMeasurable).1 (hGlp k)
  have hr : Integrable (fun ω => η ^ 2 / 2 * L ^ 2 * (n + 6 : ℝ) ^ 3 +
      2 * (n + 4) * ‖gradient (fun a => F a (ξ k ω)) (X k ω)‖ ^ 2) μ :=
    (integrable_const _).add (hgi.const_mul _)
  have hl : Integrable (fun ω => ∫ a, q (a, Z ω) ∂standardGaussian n) μ := by
    have hm := hind.map_prod_eq_prod_map_map (hu k).1.aemeasurable hZ.aemeasurable
    have hp : Integrable q ((standardGaussian n).prod (μ.map Z)) := by
      rw [← (hu k).2.1, ← hm]
      exact (integrable_map_measure hq.aestronglyMeasurable
        ((hu k).1.prodMk hZ).aemeasurable).2 hqi
    exact (integrable_map_measure hp.integral_prod_right.aestronglyMeasurable
      hZ.aemeasurable).1 hp.integral_prod_right
  have hm := integral_mono_ae hl hr hpoint
  rw [integral_add (integrable_const _) (hgi.const_mul _), integral_const,
    integral_const_mul] at hm
  simp only [probReal_univ, one_smul] at hm
  have he' : (∫ ω, ‖H k ω‖ ^ 2 ∂μ) =
      ∫ ω, ∫ a, q (a, Z ω) ∂standardGaussian n ∂μ := by
    simpa only [q, Z, ← hH] using he
  rw [he']
  exact hm.trans (add_le_add_right (mul_le_mul_of_nonneg_left hb
    (show (0 : ℝ) ≤ 2 * (n + 4) by positivity)) _)

set_option maxHeartbeats 2000000 in
lemma audit_gaussian_run_difference_integrable {n : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : AuditE n → ℝ} {L η : ℝ} (hf : SmoothObjective f L) (hη : 0 < η)
    {X : Ω → AuditE n} (hX : Measurable X)
    (hg : Integrable (fun ω => ‖gradient f (X ω)‖) μ) :
    Integrable (fun z : AuditE n × Ω =>
      ((f (X z.2 + η • z.1) - f (X z.2)) / η) • z.1)
      ((standardGaussian n).prod μ) := by
  letI := audit_standardGaussian_probability n
  have h2 := audit_gaussian_integrable_norm_pow n 2
  have h3 := audit_gaussian_integrable_norm_pow n 3
  apply ((h2.mul_prod hg).add
    ((h3.const_mul (L / 2 * η)).mul_prod (integrable_const (1 : ℝ)))).mono' (by
      have hc := hf.2.1.continuous.measurable
      exact ((((hc.comp ((hX.comp measurable_snd).add (measurable_fst.const_smul η))).sub
        (hc.comp (hX.comp measurable_snd))).div_const η).smul measurable_fst).aestronglyMeasurable)
  filter_upwards [] with z
  have hb := audit_smooth_increment_bound hf (X z.2) (η • z.1)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hη] at hb
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hη]
  have hh : |f (X z.2 + η • z.1) - f (X z.2)| / η ≤
      ‖gradient f (X z.2)‖ * ‖z.1‖ + L / 2 * η * ‖z.1‖ ^ 2 :=
    (div_le_iff₀ hη).2 (by nlinarith [hb])
  have hm := mul_le_mul_of_nonneg_right hh (norm_nonneg z.1)
  dsimp only [Pi.add_apply]
  nlinarith [hm]

set_option maxHeartbeats 2000000 in
lemma audit_zero_unbiased {n K : ℕ} {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : AuditE n → ℝ} {L σ η : ℝ}
    {history : ℕ → MeasurableSpace Ω} {X H : Fin K → Ω → AuditE n}
    (ho : ZeroOracle μ f L σ η history X H) (hf : SmoothObjective f L) (hη : 0 < η)
    (k : Fin K) (hsub : history k.val ≤ m)
    (hX : StronglyMeasurable[history k.val] (X k))
    (hg : MemLp (fun ω => gradient f (X k ω)) 2 μ)
    (hsm : Integrable (fun ω => gradient (gaussianSmooth f η) (X k ω)) μ)
    (had : StronglyMeasurable[history k.val]
      (fun ω => gradient (gaussianSmooth f η) (X k ω))) :
    μ[H k | history k.val] =ᵐ[μ]
      fun ω => gradient (gaussianSmooth f η) (X k ω) := by
  classical
  rcases ho with ⟨Ξ, mΞ, ρ, F, ξ, u, hρ, hsmooth, hmean, hξ, hu, hi, hH,
    hA, hval, hF, hHlp, hshift, hGlp⟩
  letI := audit_standardGaussian_probability n
  have hXm := (hX.mono hsub).measurable
  have hHi := (hHlp k).integrable (by norm_num)
  have hdet := audit_gaussian_run_difference_integrable hf hη hXm
    (hg.integrable (by norm_num)).norm
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hsub hHi
    (fun _ _ _ => hsm.integrableOn) _ had.aestronglyMeasurable
  intro s hs _
  have hsmset := hsub s hs
  let W : Ω → ℝ × (AuditE n × Ξ) :=
    fun ω => (s.indicator (fun _ => (1 : ℝ)) ω, X k ω, ξ k ω)
  have hW : Measurable W :=
    (measurable_const.indicator hsmset).prodMk (hXm.prodMk (hξ k).1)
  have hWh : @Measurable Ω (ℝ × (AuditE n × Ξ))
      (history k.val ⊔ MeasurableSpace.comap (ξ k) mΞ) _ W :=
    ((measurable_const.indicator hs).mono le_sup_left le_rfl).prodMk
      ((hX.mono le_sup_left).measurable.prodMk
        ((show @Measurable Ω Ξ (MeasurableSpace.comap (ξ k) mΞ) mΞ (ξ k) from
          measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl))
  have hind : IndepFun (u k) W μ :=
    indep_of_indep_of_le_right (hi k) hWh.comap_le
  let q : AuditE n × (ℝ × (AuditE n × Ξ)) → AuditE n :=
    fun z => z.2.1 • finiteDifference F η z.2.2.1 z.2.2.2 z.1
  have hq : Measurable q := by
    dsimp [q, finiteDifference]
    apply Measurable.smul measurable_snd.fst
    exact (((hF.comp ((measurable_snd.snd.fst.add
      (measurable_fst.const_smul η)).prodMk measurable_snd.snd.snd)).sub
        (hF.comp (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd))).div_const η).smul
          measurable_fst
  have hqe (ω : Ω) : q (u k ω, W ω) = s.indicator (H k) ω := by
    by_cases hω : ω ∈ s <;> simp [q, W, hω, hH]
  have hqi : Integrable (fun ω => q (u k ω, W ω)) μ := by
    simpa only [hqe] using hHi.indicator hsmset
  have hprod := audit_independent_integrable (hu k).1 hW hind q hq hqi
  rw [(hu k).2.1] at hprod
  have he := audit_independent_fubini (hu k).1 hW hind q hq hqi
  rw [(hu k).2.1] at he
  have hscalar (v : AuditE n) :
      (∫ ω in s, F (X k ω + v) (ξ k ω) ∂μ) =
        ∫ ω in s, f (X k ω + v) ∂μ := by
    calc
      _ = ∫ ω in s, μ[fun ω => F (X k ω + v) (ξ k ω) | history k.val] ω ∂μ :=
        (setIntegral_condExp hsub (hshift k v).1 hs).symm
      _ = _ := setIntegral_congr_ae hsmset
        ((hshift k v).2.mono (fun ω hω _ => hω))
  let d : AuditE n × Ω → AuditE n := fun z =>
    s.indicator (fun ω => ((f (X k ω + η • z.1) - f (X k ω)) / η) • z.1) z.2
  have hd : Integrable d ((standardGaussian n).prod μ) := by
    have hh := hdet.indicator (measurable_snd hsmset)
    convert hh using 1
    ext z
    by_cases hz : z.2 ∈ s <;> simp [d, hz]
  have hinner (a : AuditE n) : (∫ ω, q (a, W ω) ∂μ) = ∫ ω, d (a, ω) ∂μ := by
    have hp : (fun ω => q (a, W ω)) = s.indicator
        (fun ω => ((F (X k ω + η • a) (ξ k ω) - F (X k ω) (ξ k ω)) / η) • a) := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [q, W, finiteDifference, hω]
    rw [hp, integral_indicator hsmset]
    change _ = ∫ ω, s.indicator
      (fun ω => ((f (X k ω + η • a) - f (X k ω)) / η) • a) ω ∂μ
    rw [integral_indicator hsmset, integral_smul_const, integral_smul_const,
      integral_div, integral_div,
      integral_sub (hshift k (η • a)).1.integrableOn (hval k).1.integrableOn]
    have hfshift : Integrable (fun ω => f (X k ω + η • a)) (μ.restrict s) := by
      exact (integrable_condExp.congr (hshift k (η • a)).2).integrableOn
    have hfbase : Integrable (fun ω => f (X k ω)) (μ.restrict s) := by
      exact (integrable_condExp.congr (hval k).2).integrableOn
    rw [integral_sub hfshift hfbase, hscalar (η • a)]
    have hb := hscalar 0
    simp only [add_zero] at hb
    rw [hb]
  have hout (ω : Ω) : (∫ a, d (a, ω) ∂standardGaussian n) =
      s.indicator (fun ω => gradient (gaussianSmooth f η) (X k ω)) ω := by
    by_cases hω : ω ∈ s
    · simpa only [d, Set.indicator_of_mem hω] using
        (audit_gaussian_finite_difference_identity hf hη (X k ω)).symm
    · simp [d, hω]
  calc
    _ = ∫ ω, ∫ a, d (a, ω) ∂standardGaussian n ∂μ := by
      simp only [hout]; exact (integral_indicator hsmset).symm
    _ = ∫ a, ∫ ω, d (a, ω) ∂μ ∂standardGaussian n := (integral_prod_symm d hd).symm.trans
      (integral_prod d hd)
    _ = ∫ a, ∫ ω, q (a, W ω) ∂μ ∂standardGaussian n := by simp_rw [hinner]
    _ = ∫ ω, ∫ a, q (a, W ω) ∂standardGaussian n ∂μ :=
      (integral_prod _ hprod).symm.trans (integral_prod_symm _ hprod)
    _ = _ := by rw [← he]; simp only [hqe]; exact integral_indicator hsmset

lemma audit_gaussian_gradient_continuous {n : ℕ} {f : AuditE n → ℝ} {L η : ℝ}
    (hf : SmoothObjective f L) : Continuous (gradient (gaussianSmooth f η)) := by
  apply (show LipschitzWith ⟨L, hf.1.le⟩ (gradient (gaussianSmooth f η)) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact audit_gaussian_gradient_lipschitz hf η y x

lemma audit_gaussian_gradient_memLp {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : AuditE n → ℝ} {L η : ℝ}
    (hf : SmoothObjective f L) (hη : 0 < η) {X : Ω → AuditE n}
    (hX : StronglyMeasurable X) (hg : MemLp (fun ω => gradient f (X ω)) 2 μ) :
    MemLp (fun ω => gradient (gaussianSmooth f η) (X ω)) 2 μ := by
  have hc := (audit_gaussian_gradient_continuous (η := η) hf).comp_stronglyMeasurable hX
  have hgc := (audit_gradient_continuous hf).comp_stronglyMeasurable hX
  have hb : MemLp (fun ω => gradient (gaussianSmooth f η) (X ω) - gradient f (X ω)) 2 μ :=
    MemLp.of_bound (hc.sub hgc).aestronglyMeasurable _
      (Filter.Eventually.of_forall (fun ω => audit_gaussian_gradient_bias hf hη (X ω)))
  convert hb.add hg using 1
  ext ω
  simp only [Pi.add_apply, sub_add_cancel]

lemma audit_zero_centered {n K : ℕ} {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : AuditE n → ℝ} {L σ η : ℝ}
    {history : ℕ → MeasurableSpace Ω} {X H : Fin K → Ω → AuditE n}
    (ho : ZeroOracle μ f L σ η history X H) (hf : SmoothObjective f L) (hη : 0 < η)
    (k : Fin K) (hsub : history k.val ≤ m)
    (hX : StronglyMeasurable[history k.val] (X k))
    (hg : MemLp (fun ω => gradient f (X k ω)) 2 μ) :
    MemLp (fun ω => H k ω - gradient (gaussianSmooth f η) (X k ω)) 2 μ ∧
    μ[fun ω => H k ω - gradient (gaussianSmooth f η) (X k ω) | history k.val] =ᵐ[μ] 0 := by
  have hsm := audit_gaussian_gradient_memLp hf hη (hX.mono hsub) hg
  have had := (audit_gaussian_gradient_continuous (η := η) hf).comp_stronglyMeasurable hX
  have hH := ho.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.1 k
  have hu := audit_zero_unbiased ho hf hη k hsub hX hg
    (hsm.integrable (by norm_num)) had
  refine ⟨hH.sub hsm, ?_⟩
  have hh := condExp_sub (hH.integrable (by norm_num)) (hsm.integrable (by norm_num))
    (m := history k.val)
  have hid := condExp_of_stronglyMeasurable hsub had (hsm.integrable (by norm_num))
  filter_upwards [hh, hu] with ω hh hu
  simpa only [Pi.sub_def, Pi.sub_apply, hid, hu, sub_self, Pi.zero_apply] using hh

set_option maxHeartbeats 2000000 in
lemma audit_gaussian_convex_inner {n : ℕ} {f : AuditE n → ℝ} {L η : ℝ}
    (hf : SmoothObjective f L) (hc : ConvexOn ℝ Set.univ f)
    {xs : AuditE n} (hx : IsMinOn f Set.univ xs) (x : AuditE n) :
    f x - optimum f - η ^ 2 * L * n ≤
      inner ℝ (x - xs) (gradient (gaussianSmooth f η) x) := by
  letI := audit_standardGaussian_probability n
  have hp (u : AuditE n) := audit_convex_support hf.2.1 hc (x + η • u) (xs - x)
  have hv : ∀ u : AuditE n, x + η • u + (xs - x) = xs + η • u := by intro u; module
  simp_rw [hv] at hp
  have hgi := audit_gaussian_integrable_gradient hf η x
  have hii : Integrable (fun u => inner ℝ (xs - x) (gradient f (x + η • u)))
      (standardGaussian n) := (innerSL ℝ (xs - x)).integrable_comp hgi
  have hh := integral_mono ((audit_gaussian_integrable_smooth hf η x).add hii)
    (audit_gaussian_integrable_smooth hf η xs) (fun u => by
      simpa only [Pi.add_apply, real_inner_comm] using hp u)
  simp only [Pi.add_apply] at hh
  rw [integral_add (audit_gaussian_integrable_smooth hf η x) hii, integral_inner hgi] at hh
  rw [← audit_gaussian_gradient_formula hf] at hh
  have hb := audit_gaussian_value_bound hf η x
  have hs := audit_gaussian_value_bound hf η xs
  have hm := audit_minimum_optimum hf hx
  change gaussianSmooth f η x + inner ℝ (xs - x) (gradient (gaussianSmooth f η) x) ≤
    gaussianSmooth f η xs at hh
  have hn : inner ℝ (xs - x) (gradient (gaussianSmooth f η) x) =
      -inner ℝ (x - xs) (gradient (gaussianSmooth f η) x) := by
    rw [← neg_sub x xs, inner_neg_left]
  rw [hn] at hh
  rw [hm]
  linarith [(abs_le.mp hb).1, (abs_le.mp hs).2]

set_option maxHeartbeats 2000000 in
lemma audit_gaussian_bias_sq {n : ℕ} {f : AuditE n → ℝ} {L η : ℝ}
    (hf : SmoothObjective f L) (hη : 0 < η) (x : AuditE n) :
    ‖gradient (gaussianSmooth f η) x - gradient f x‖ ^ 2 ≤
      η ^ 2 * L ^ 2 * (n + 4 : ℝ) ^ 3 / 2 := by
  have h := audit_gaussian_gradient_bias hf hη x
  have hn : (0 : ℝ) ≤ n + 3 := by positivity
  have hp : ((n + 3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n + 3 : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
    norm_num
  have hs := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ η / 2 * L *
      (n + 3 : ℝ) ^ (3 / 2 : ℝ) from
        mul_nonneg (mul_nonneg (div_nonneg hη.le (by norm_num)) hf.1.le)
          (Real.rpow_nonneg hn _))).2 h
  rw [mul_pow, mul_pow, div_pow, hp] at hs
  have hn' : (n + 3 : ℝ) ^ 3 ≤ 2 * (n + 4 : ℝ) ^ 3 := by
    have := Nat.cast_nonneg (α := ℝ) n
    nlinarith [sq_nonneg (n : ℝ)]
  have hm := mul_le_mul_of_nonneg_left hn' (show 0 ≤ η ^ 2 * L ^ 2 / 4 by positivity)
  nlinarith


lemma audit_integral_inner_centered {n : ℕ} {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {h : MeasurableSpace Ω} (hsub : h ≤ m)
    {a b c : Ω → AuditE n} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hc : MemLp c 2 μ) (had : StronglyMeasurable[h] a)
    (hz : μ[fun ω => b ω - c ω | h] =ᵐ[μ] 0) :
    (∫ ω, inner ℝ (a ω) (b ω) ∂μ) = ∫ ω, inner ℝ (a ω) (c ω) ∂μ := by
  letI : MeasurableSpace Ω := m
  have hzero := @audit_conditional_orthogonality n Ω m μ _ h hsub
    a (fun ω => b ω - c ω) ha (hb.sub hc) had hz
  simp_rw [inner_sub_right] at hzero
  rw [integral_sub (audit_integrable_inner ha hb) (audit_integrable_inner ha hc)] at hzero
  exact sub_eq_zero.mp hzero

set_option maxHeartbeats 4000000 in
lemma audit_zero_nonconvex {n N : ℕ} (hN : 0 < N) {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : AuditE n → ℝ} {L σ η : ℝ}
    {x₀ : AuditE n} {γ : Fin N → ℝ} (hf : SmoothObjective f L) (hη : 0 < η)
    (hγ : ∀ k, 0 < γ k ∧ γ k < 1 / (2 * (n + 4) * L))
    (r : AuditRun n N Ω μ x₀ γ (zeroWeight n L γ))
    (hi : RunIntegrable μ f r)
    (ho : ZeroOracle μ f L σ η r.history (fun k => r.X k.val) r.H) :
    (1 / L) * (∫ ω, ‖gradient f (runOutput r ω)‖ ^ 2 ∂μ) ≤
      (initialRadius f L x₀ ^ 2 + 2 * η ^ 2 * (n + 4) *
        (1 + L * (n + 4) ^ 2 * ∑ k, (γ k / 4 + L * γ k ^ 2)) +
          2 * (n + 4) * σ ^ 2 * ∑ k, γ k ^ 2) / (∑ k, zeroWeight n L γ k) := by
  classical
  have hgc := audit_gradient_continuous hf
  have hsgc := audit_gaussian_gradient_continuous (η := η) hf
  have hL := hf.1
  have hg (k : ℕ) (hk : k ≤ N) := (hi.1 k hk).2.1
  have hgs (k : ℕ) : StronglyMeasurable[r.history k] (fun ω => gradient f (r.X k ω)) :=
    hgc.comp_stronglyMeasurable (r.adapted k)
  have hsm (k : Fin N) := audit_gaussian_gradient_memLp hf hη
    ((r.adapted k.val).mono (r.subordinate _)) (hg k.val (by omega))
  have hH (k : Fin N) : MemLp (r.H k) 2 μ := by
    rcases ho with ⟨Ξ, mΞ, ρ, F, ξ, u, hρ, hsmooth, hmean, hξ, hu, hind, hdef,
      hA, hval, hF, hHlp, hshift, hGlp⟩
    exact hHlp k
  have hs (k : ℕ) (hk : k ≤ N) : Integrable (fun ω => ‖gradient f (r.X k ω)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hg k hk).aestronglyMeasurable).1 (hg k hk)
  have hz (k : Fin N) := (audit_zero_centered ho hf hη k (r.subordinate _)
    (r.adapted _) (hg k.val (by omega))).2
  have hc6 : (n + 6 : ℝ) ^ 3 ≤ 4 * (n + 4 : ℝ) ^ 3 := by
    have := Nat.cast_nonneg (α := ℝ) n
    nlinarith [sq_nonneg (n : ℝ)]
  have hnorm (k : Fin N) : (∫ ω, ‖r.H k ω‖ ^ 2 ∂μ) ≤
      2 * η ^ 2 * L ^ 2 * (n + 4 : ℝ) ^ 3 +
        2 * (n + 4) * ((∫ ω, ‖gradient f (r.X k.val ω)‖ ^ 2 ∂μ) + σ ^ 2) := by
    have hh := audit_zero_second_moment ho hf.1 hη k (r.subordinate _)
      (r.adapted _) (hg k.val (by omega)) (hgs _)
    have hm := mul_le_mul_of_nonneg_left hc6 (show 0 ≤ η ^ 2 / 2 * L ^ 2 by positivity)
    nlinarith
  have hinner (k : Fin N) :
      ((∫ ω, ‖gradient f (r.X k.val ω)‖ ^ 2 ∂μ) -
        η ^ 2 * L ^ 2 * (n + 4 : ℝ) ^ 3 / 2) / 2 ≤
      ∫ ω, inner ℝ (gradient f (r.X k.val ω)) (r.H k ω) ∂μ := by
    rw [audit_integral_inner_centered (r.subordinate _) (hg k.val (by omega))
      (hH k) (hsm k) (hgs _) (hz k)]
    have hp (ω : Ω) := sq_nonneg ‖gradient (gaussianSmooth f η) (r.X k.val ω)‖
    have hb (ω : Ω) := audit_gaussian_bias_sq hf hη (r.X k.val ω)
    simp only [norm_sub_sq_real] at hb
    have hh := integral_mono
      (((hs k.val (by omega)).sub (integrable_const
        (η ^ 2 * L ^ 2 * (n + 4 : ℝ) ^ 3 / 2))).div_const 2)
      (audit_integrable_inner (hg k.val (by omega)) (hsm k))
      (fun ω => by have hh := hb ω; rw [real_inner_comm] at hh
                   simp only [Pi.sub_apply]; nlinarith [hp ω])
    simp only [Pi.sub_def] at hh
    simpa only [integral_div, integral_sub (hs k.val (by omega)) (integrable_const _),
      integral_const, probReal_univ, one_smul] using hh
  have hw := zeroWeight_positive hf.1 hγ
  have hW : 0 < ∑ k, zeroWeight n L γ k :=
    Finset.sum_pos (fun k _ => hw k) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hstep (k : Fin N) : zeroWeight n L γ k *
      (∫ ω, ‖gradient f (r.X k.val ω)‖ ^ 2 ∂μ) ≤
      2 * ((∫ ω, f (r.X k.val ω) ∂μ) - (∫ ω, f (r.X (k.val + 1) ω) ∂μ)) +
        η ^ 2 * L ^ 2 * (n + 4 : ℝ) ^ 3 / 2 * γ k +
        (2 * η ^ 2 * L ^ 3 * (n + 4 : ℝ) ^ 3 + 2 * L * (n + 4) * σ ^ 2) * γ k ^ 2 := by
    have hp (ω : Ω) := audit_smooth_descent hf (r.X k.val ω) (-(γ k) • r.H k ω)
    simp only [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq] at hp
    have hu (ω : Ω) : r.X k.val ω + -(γ k) • r.H k ω = r.X (k.val + 1) ω := by
      rw [r.update]; module
    simp_rw [hu, ← mul_assoc] at hp
    have hfi := (hi.1 k.val (by omega)).2.2
    have hii := (audit_integrable_inner (hg k.val (by omega)) (hH k)).const_mul (-γ k)
    have hni := ((memLp_two_iff_integrable_sq_norm (hH k).aestronglyMeasurable).1
      (hH k)).const_mul (L / 2 * γ k ^ 2)
    have hh := integral_mono (hi.1 (k.val + 1) (by omega)).2.2 ((hfi.add hii).add hni) hp
    simp only [Pi.add_apply] at hh
    have hia := integral_add (hfi.add hii) hni
    have hib := integral_add hfi hii
    simp only [Pi.add_apply] at hia hib
    rw [hia, hib] at hh
    simp only [integral_const_mul] at hh
    have hb := mul_le_mul_of_nonneg_left (hnorm k) (show 0 ≤ L / 2 * γ k ^ 2 by positivity)
    have hi' := mul_le_mul_of_nonneg_left (hinner k) (hγ k).1.le
    dsimp [zeroWeight]
    nlinarith [hi']
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hstep k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [audit_telescope N (fun j => ∫ ω, f (r.X j ω) ∂μ)] at hsum
  have hstart : (∫ ω, f (r.X 0 ω) ∂μ) = f x₀ := by simp_rw [r.start]; simp
  rw [hstart] at hsum
  have hend : optimum f ≤ ∫ ω, f (r.X N ω) ∂μ := by
    simpa using integral_mono (integrable_const (optimum f)) (hi.1 N le_rfl).2.2
      (fun ω => csInf_le hf.2.2.1 (Set.mem_range_self _))
  rw [audit_runOutput_integral r hw (fun x => ‖gradient f x‖ ^ 2)
    (hgc.norm.pow 2).measurable (fun k => hs _ (by omega)) hi.2.1]
  have heq : (∑ k, (zeroWeight n L γ k / ∑ j, zeroWeight n L γ j) *
      ∫ ω, ‖gradient f (r.X k.val ω)‖ ^ 2 ∂μ) =
      (∑ k, zeroWeight n L γ k * ∫ ω, ‖gradient f (r.X k.val ω)‖ ^ 2 ∂μ) /
        ∑ j, zeroWeight n L γ j := by simp_rw [div_mul_eq_mul_div]; rw [Finset.sum_div]
  rw [heq, ← mul_div_assoc, div_le_div_iff_of_pos_right hW, one_div_mul_eq_div]
  have hsplit : (∑ k, (γ k / 4 + L * γ k ^ 2)) =
      (∑ k, γ k) / 4 + L * ∑ k, γ k ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  rw [hsplit]
  apply (div_le_iff₀ hf.1).2
  have hrad := (eq_div_iff hf.1.ne').1 (initialRadius_sq hf x₀)
  have hn := Nat.cast_nonneg (α := ℝ) n
  have heta : 0 ≤ 2 * η ^ 2 * (n + 4 : ℝ) * L := by
    exact mul_nonneg (by positivity) hf.1.le
  nlinarith

set_option maxHeartbeats 4000000 in
theorem prove_claim_6 : claim_6 := by
  intro n N hn hN Ω m μ hμ f L σ η x₀ γ hf hσ hη hγ r hi ho
  classical
  have hL := hf.1
  refine ⟨audit_zero_nonconvex hN hf hη hγ r hi ho, ?_⟩
  intro hc xs hx
  have hgc := audit_gradient_continuous hf
  have hg (k : ℕ) (hk : k ≤ N) := (hi.1 k hk).2.1
  have hgs (k : ℕ) : StronglyMeasurable[r.history k] (fun ω => gradient f (r.X k ω)) :=
    hgc.comp_stronglyMeasurable (r.adapted k)
  have hsm (k : Fin N) := audit_gaussian_gradient_memLp hf hη
    ((r.adapted k.val).mono (r.subordinate _)) (hg k.val (by omega))
  have hH (k : Fin N) : MemLp (r.H k) 2 μ := by
    rcases ho with ⟨Ξ, mΞ, ρ, F, ξ, u, hρ, hsmooth, hmean, hξ, hu, hind, hdef,
      hA, hval, hF, hHlp, hshift, hGlp⟩
    exact hHlp k
  have hs (k : ℕ) (hk : k ≤ N) : Integrable (fun ω => ‖gradient f (r.X k ω)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hg k hk).aestronglyMeasurable).1 (hg k hk)
  have hz (k : Fin N) := (audit_zero_centered ho hf hη k (r.subordinate _)
    (r.adapted _) (hg k.val (by omega))).2
  have hdist (k : ℕ) (hk : k ≤ N) : MemLp (fun ω => r.X k ω - xs) 2 μ :=
    (hi.1 k hk).1.sub (memLp_const xs)
  have hds (k : ℕ) (hk : k ≤ N) : Integrable (fun ω => ‖r.X k ω - xs‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hdist k hk).aestronglyMeasurable).1 (hdist k hk)
  have hgap (k : ℕ) (hk : k ≤ N) : Integrable (fun ω => f (r.X k ω) - optimum f) μ :=
    (hi.1 k hk).2.2.sub (integrable_const _)
  have hnorm (k : Fin N) : (∫ ω, ‖r.H k ω‖ ^ 2 ∂μ) ≤
      2 * η ^ 2 * L ^ 2 * (n + 4 : ℝ) ^ 3 +
        4 * L * (n + 4) * (∫ ω, f (r.X k.val ω) - optimum f ∂μ) +
          2 * (n + 4) * σ ^ 2 := by
    have hh := audit_zero_second_moment ho hf.1 hη k (r.subordinate _)
      (r.adapted _) (hg k.val (by omega)) (hgs _)
    have hp (ω : Ω) : ‖gradient f (r.X k.val ω)‖ ^ 2 ≤
        2 * L * (f (r.X k.val ω) - optimum f) :=
      by have hh := (div_le_iff₀ (mul_pos (by norm_num) hf.1)).1
           (audit_gradient_gap hf (r.X k.val ω)); nlinarith
    have hb := integral_mono (hs k.val (by omega))
      ((hgap k.val (by omega)).const_mul (2 * L)) hp
    rw [integral_const_mul] at hb
    have hc6 : (n + 6 : ℝ) ^ 3 ≤ 4 * (n + 4 : ℝ) ^ 3 := by
      have := Nat.cast_nonneg (α := ℝ) n
      nlinarith [sq_nonneg (n : ℝ)]
    have hm := mul_le_mul_of_nonneg_left hc6 (show 0 ≤ η ^ 2 / 2 * L ^ 2 by positivity)
    have hmul := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 * (n + 4) by positivity)
    nlinarith
  have hinner (k : Fin N) : (∫ ω, f (r.X k.val ω) - optimum f ∂μ) - η ^ 2 * L * n ≤
      ∫ ω, inner ℝ (r.X k.val ω - xs) (r.H k ω) ∂μ := by
    rw [audit_integral_inner_centered (r.subordinate _) (hdist k.val (by omega))
      (hH k) (hsm k) ((r.adapted _).sub stronglyMeasurable_const) (hz k)]
    have hh := integral_mono ((hgap k.val (by omega)).sub (integrable_const (η ^ 2 * L * n)))
      (audit_integrable_inner (hdist k.val (by omega)) (hsm k))
      (fun ω => audit_gaussian_convex_inner hf hc hx (r.X k.val ω))
    simp only [Pi.sub_def] at hh
    simpa only [integral_sub (hgap k.val (by omega)) (integrable_const _),
      integral_const, probReal_univ, one_smul] using hh
  have hw := zeroWeight_positive hf.1 hγ
  have hW : 0 < ∑ k, zeroWeight n L γ k :=
    Finset.sum_pos (fun k _ => hw k) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hstep (k : Fin N) : 2 * zeroWeight n L γ k *
      (∫ ω, f (r.X k.val ω) - optimum f ∂μ) ≤
      (∫ ω, ‖r.X k.val ω - xs‖ ^ 2 ∂μ) -
        (∫ ω, ‖r.X (k.val + 1) ω - xs‖ ^ 2 ∂μ) +
          2 * η ^ 2 * L * (n + 4 : ℝ) * γ k +
          (2 * η ^ 2 * L ^ 2 * (n + 4 : ℝ) ^ 3 + 2 * (n + 4) * σ ^ 2) * γ k ^ 2 := by
    have hp (ω : Ω) : ‖r.X (k.val + 1) ω - xs‖ ^ 2 =
        ‖r.X k.val ω - xs‖ ^ 2 - 2 * γ k * inner ℝ (r.X k.val ω - xs) (r.H k ω) +
          γ k ^ 2 * ‖r.H k ω‖ ^ 2 := by
      rw [r.update]
      have heq : r.X k.val ω - γ k • r.H k ω - xs =
          (r.X k.val ω - xs) - γ k • r.H k ω := by module
      rw [heq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hii := (audit_integrable_inner (hdist k.val (by omega)) (hH k)).const_mul (2 * γ k)
    have hni := ((memLp_two_iff_integrable_sq_norm (hH k).aestronglyMeasurable).1
      (hH k)).const_mul (γ k ^ 2)
    have hh := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall hp)
    have hia := integral_add ((hds k.val (by omega)).sub hii) hni
    have hib := integral_sub (hds k.val (by omega)) hii
    simp only [Pi.sub_apply] at hia hib
    rw [hia, hib] at hh
    simp only [integral_const_mul] at hh
    have hb := mul_le_mul_of_nonneg_left (hnorm k) (sq_nonneg (γ k))
    have hi' := mul_le_mul_of_nonneg_left (hinner k) (hγ k).1.le
    have hconst : 0 ≤ 8 * η ^ 2 * L * γ k :=
      mul_nonneg (mul_nonneg (by positivity) hf.1.le) (hγ k).1.le
    dsimp [zeroWeight]
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hstep k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [audit_telescope N (fun j => ∫ ω, ‖r.X j ω - xs‖ ^ 2 ∂μ)] at hsum
  have hstart : (∫ ω, ‖r.X 0 ω - xs‖ ^ 2 ∂μ) = ‖x₀ - xs‖ ^ 2 := by
    simp_rw [r.start]; simp
  rw [hstart] at hsum
  have hend : 0 ≤ ∫ ω, ‖r.X N ω - xs‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [audit_runOutput_integral r hw (fun x => f x - optimum f)
    (hf.2.1.continuous.sub continuous_const).measurable (fun k => hgap _ (by omega)) hi.2.2]
  apply (le_div_iff₀ (mul_pos (by norm_num) hW)).2
  have heq : (∑ k, (zeroWeight n L γ k / ∑ j, zeroWeight n L γ j) *
      ∫ ω, f (r.X k.val ω) - optimum f ∂μ) * (2 * ∑ j, zeroWeight n L γ j) =
      ∑ k, 2 * zeroWeight n L γ k * ∫ ω, f (r.X k.val ω) - optimum f ∂μ := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    field_simp
  rw [heq]
  have hsplit : (∑ k, (γ k + L * (n + 4 : ℝ) ^ 2 * γ k ^ 2)) =
      (∑ k, γ k) + L * (n + 4 : ℝ) ^ 2 * ∑ k, γ k ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit]
  nlinarith

theorem prove_claim_7 : claim_7 := claim_7_of_claim_6 prove_claim_6

end Audit.A3872
