import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3908

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ENNReal

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure Problem (d N : ℕ) where
  p : Fin N → ℝ
  p_nonneg : ∀ k, 0 ≤ p k
  p_sum : ∑ k, p k = 1
  F : Fin N → Vec d → ℝ
  L : ℝ
  mu : ℝ
  L_pos : 0 < L
  mu_pos : 0 < mu
  differentiable : ∀ k, Differentiable ℝ (F k)
  smooth : ∀ k x y, F k y ≤ F k x + inner ℝ (gradient (F k) x) (y - x) + L / 2 * ‖y - x‖ ^ 2
  convex : ∀ k x y, F k x + inner ℝ (gradient (F k) x) (y - x) + mu / 2 * ‖y - x‖ ^ 2 ≤ F k y
  localMin : Fin N → Vec d
  local_minimal : ∀ k, IsMinOn (F k) Set.univ (localMin k)
  optimum : Vec d
  global_minimal : IsMinOn (fun x => ∑ k, p k * F k x) Set.univ optimum

noncomputable def globalF {d N} (P : Problem d N) (x : Vec d) : ℝ := ∑ k, P.p k * P.F k x
noncomputable def gap {d N} (P : Problem d N) : ℝ := globalF P P.optimum - ∑ k, P.p k * P.F k (P.localMin k)
noncomputable def weightedMean {d N} (p : Fin N → ℝ) (x : Fin N → Vec d) : Vec d := ∑ k, p k • x k
noncomputable def sampleI {d N K} (v : Fin N → Vec d) (s : Fin K → Fin N) : Vec d := (1 / (K : ℝ)) • ∑ j, v (s j)
noncomputable def sampleII {d N} (K : ℕ) (v : Fin N → Vec d) (s : Finset (Fin N)) : Vec d := (1 / (K : ℝ)) • ∑ j ∈ s, v j
noncomputable def expectI {N K} {V : Type*} [AddCommMonoid V] [Module ℝ V] (p : Fin N → ℝ) (f : (Fin K → Fin N) → V) : V := ∑ s, (∏ j, p (s j)) • f s
noncomputable def expectII {N} {V : Type*} [AddCommMonoid V] [Module ℝ V] (K : ℕ) (f : Finset (Fin N) → V) : V := (1 / ((Finset.univ : Finset (Fin N)).powersetCard K).card : ℝ) • ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard K, f s

structure FedProcess (Ω : Type*) (d N K : ℕ) where
  w : ℕ → Fin N → Ω → Vec d
  g : ℕ → Fin N → Ω → Vec d
  eta : ℕ → ℝ
  E : ℕ
  E_pos : 0 < E
  indices : ℕ → Ω → (Fin K → Fin N)
  subsets : ℕ → Ω → Finset (Fin N)

noncomputable def wbar {Ω d N K} (P : Problem d N) (R : FedProcess Ω d N K) (t : ℕ) (ω : Ω) : Vec d := weightedMean P.p (fun k => R.w t k ω)
noncomputable def vlocal {Ω d N K} (R : FedProcess Ω d N K) (t : ℕ) (ω : Ω) (k : Fin N) : Vec d := R.w t k ω - R.eta t • R.g t k ω
noncomputable def vbar {Ω d N K} (P : Problem d N) (R : FedProcess Ω d N K) (t : ℕ) (ω : Ω) : Vec d := weightedMean P.p (vlocal R t ω)
noncomputable def noise {Ω d N K} (P : Problem d N) (R : FedProcess Ω d N K) (t : ℕ) (k : Fin N) (ω : Ω) : Vec d := R.g t k ω - gradient (P.F k) (R.w t k ω)
noncomputable def gnoise {Ω d N K} (P : Problem d N) (R : FedProcess Ω d N K) (t : ℕ) (ω : Ω) : Vec d := weightedMean P.p (fun k => noise P R t k ω)
noncomputable def dispersion {Ω d N K} (P : Problem d N) (R : FedProcess Ω d N K) (t : ℕ) (ω : Ω) : ℝ := ∑ k, P.p k * ‖wbar P R t ω - R.w t k ω‖ ^ 2

def Sync (E t : ℕ) : Prop := 0 < t ∧ E ∣ t

instance (E t : ℕ) : Decidable (Sync E t) := inferInstanceAs (Decidable (0 < t ∧ E ∣ t))

structure NoiseLaw {Ω d N K} [MeasurableSpace Ω] (P : Problem d N) (R : FedProcess Ω d N K) (prob : Measure Ω) where
  history : ℕ → MeasurableSpace Ω
  history_le : ∀ t, history t ≤ ‹MeasurableSpace Ω›
  increasing : Monotone history
  adapted : ∀ t k, StronglyMeasurable[history t] (R.w t k)
  g_L2 : ∀ t k, MemLp (R.g t k) 2 prob
  grad_L2 : ∀ t k, MemLp (fun ω => gradient (P.F k) (R.w t k ω)) 2 prob
  w_L2 : ∀ t k, MemLp (R.w t k) 2 prob
  unbiased : ∀ t k, prob[R.g t k | history t] =ᵐ[prob] fun ω => gradient (P.F k) (R.w t k ω)
  orthogonal : ∀ t i j, i ≠ j → (∫ ω, inner ℝ (noise P R t i ω) (noise P R t j ω) ∂prob) = 0
  inner_integrable : ∀ t i j, Integrable (fun ω => inner ℝ (noise P R t i ω) (noise P R t j ω)) prob

structure RunLaw {Ω d N K} [MeasurableSpace Ω] (P : Problem d N) (R : FedProcess Ω d N K) (prob : Measure Ω) (scheme : ℕ) : Prop where
  initial : ∀ i j, R.w 1 i =ᵐ[prob] R.w 1 j
  update : ∀ t, 1 ≤ t → ∀ k, R.w (t+1) k =ᵐ[prob] fun ω =>
    if Sync R.E (t+1) then
      if scheme = 0 then vbar P R t ω
      else if scheme = 1 then sampleI (vlocal R t ω) (R.indices (t+1) ω)
      else sampleII K (vlocal R t ω) (R.subsets (t+1) ω)
    else vlocal R t ω k
  index_measurable : ∀ t, Measurable (R.indices t)
  subset_measurable : ∀ t, Measurable (R.subsets t)
  index_independent : ∀ t, IndepFun (R.indices (t+1)) (fun ω k => vlocal R t ω k) prob
  subset_independent : ∀ t, IndepFun (R.subsets (t+1)) (fun ω k => vlocal R t ω k) prob
  index_law : scheme = 1 → ∀ t, Measure.map (R.indices t) prob = ∑ s : Fin K → Fin N, ENNReal.ofReal (∏ j, P.p (s j)) • Measure.dirac s
  subset_law : scheme = 2 → ∀ t, Measure.map (R.subsets t) prob = (((Finset.univ : Finset (Fin N)).powersetCard K).card : ℝ≥0∞)⁻¹ • ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard K, Measure.dirac s

noncomputable def budget {d N} (P : Problem d N) (sigma : Fin N → ℝ) (E : ℕ) (G : ℝ) : ℝ := ∑ k, P.p k ^ 2 * sigma k ^ 2 + 6 * P.L * gap P + 8 * ((E : ℝ)-1)^2 * G^2
noncomputable def gamma {d N} (P : Problem d N) (E : ℕ) : ℝ := max (8 * (P.L / P.mu)) (E : ℝ)

def RateStatement (scheme : ℕ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (prob : Measure Ω) [IsProbabilityMeasure prob]
    (d N K : ℕ) (P : Problem d N) (R : FedProcess Ω d N K),
    0 < d → 0 < N → 0 < K → (scheme = 2 → K < N ∧ 1 < N ∧ ∀ k, P.p k = 1 / (N : ℝ)) →
    NoiseLaw P R prob → RunLaw P R prob scheme →
    ∀ (sigma : Fin N → ℝ) (G : ℝ) (T : ℕ), 1 ≤ T → R.E ∣ T →
    (∀ t, 1 ≤ t → R.eta t = 2 / (P.mu * (gamma P R.E + t))) →
    (∀ t k, 1 ≤ t → t < T → (∫ ω, ‖noise P R t k ω‖^2 ∂prob) ≤ sigma k ^ 2) →
    (∀ t k, 1 ≤ t → t < T → (∫ ω, ‖R.g t k ω‖^2 ∂prob) ≤ G^2) →
    Integrable (fun ω => globalF P (wbar P R T ω)) prob →
    let C := if scheme = 0 then 0 else if scheme = 1 then (4 / (K : ℝ)) * (R.E : ℝ)^2 * G^2 else (((N : ℝ)-K)/((N : ℝ)-1)) * (4 / (K : ℝ)) * (R.E : ℝ)^2 * G^2
    (∫ ω, globalF P (wbar P R T ω) ∂prob) - globalF P P.optimum ≤
      (P.L / P.mu / (gamma P R.E + T - 1)) * (2 * (budget P sigma R.E G + C) / P.mu + (P.mu * gamma P R.E / 2) * ∫ ω, ‖wbar P R 1 ω - P.optimum‖^2 ∂prob)

def claim_1 : Prop := RateStatement 0
def claim_2 : Prop := RateStatement 1
def claim_3 : Prop := RateStatement 2

noncomputable def roundMap {d N} (P : Problem d N) (E : ℕ) (eta : ℝ) (x : Vec d) : Vec d := weightedMean P.p (fun k => (fun y => y - eta • gradient (P.F k) y)^[E] x)

def claim_4 : Prop :=
  ∃ (d N : ℕ) (P : Problem d N), 0 < d ∧ 1 < N ∧ P.optimum ≠ 0 ∧
    ∀ E : ℕ, 1 < E → ∃ c eta0 : ℝ, 0 < c ∧ 0 < eta0 ∧
      ∀ eta : ℝ, 0 < eta → eta < eta0 → ∃ limit : Vec d,
        (∀ x : Vec d, Tendsto (fun t : ℕ => (roundMap P E eta)^[t] x) atTop (𝓝 limit)) ∧
        c * ((E : ℝ)-1) * eta * ‖P.optimum‖ ≤ ‖limit - P.optimum‖

def claim_5 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (prob : Measure Ω) [IsProbabilityMeasure prob]
    (d N K : ℕ) (P : Problem d N) (R : FedProcess Ω d N K), NoiseLaw P R prob →
    ∀ t, 0 < R.eta t → R.eta t ≤ 1 / (4 * P.L) →
      (∫ ω, ‖vbar P R t ω - P.optimum‖^2 ∂prob) ≤
        (1 - R.eta t * P.mu) * (∫ ω, ‖wbar P R t ω - P.optimum‖^2 ∂prob) +
        R.eta t ^ 2 * (∫ ω, ‖gnoise P R t ω‖^2 ∂prob) +
        6 * P.L * R.eta t ^ 2 * gap P + 2 * ∫ ω, dispersion P R t ω ∂prob

def claim_6 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (prob : Measure Ω) [IsProbabilityMeasure prob]
    (d N K : ℕ) (P : Problem d N) (R : FedProcess Ω d N K), NoiseLaw P R prob →
    ∀ (t : ℕ) (sigma : Fin N → ℝ),
      (∀ k, (∫ ω, ‖noise P R t k ω‖^2 ∂prob) ≤ sigma k ^ 2) →
      (∫ ω, ‖gnoise P R t ω‖^2 ∂prob) ≤ ∑ k, P.p k ^ 2 * sigma k ^ 2

def claim_7 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (prob : Measure Ω) [IsProbabilityMeasure prob]
    (d N K : ℕ) (P : Problem d N) (R : FedProcess Ω d N K), NoiseLaw P R prob →
    ∀ scheme : ℕ, RunLaw P R prob scheme →
      (∀ t, 0 ≤ R.eta t) → Antitone R.eta → (∀ t, R.eta t ≤ 2 * R.eta (t + R.E)) →
      ∀ (G : ℝ) (t : ℕ), 1 ≤ t →
        (∀ s k, 1 ≤ s → s < t → (∫ ω, ‖R.g s k ω‖^2 ∂prob) ≤ G^2) →
        (∫ ω, dispersion P R t ω ∂prob) ≤ 4 * R.eta t ^ 2 * ((R.E : ℝ)-1)^2 * G^2

def claim_8 : Prop :=
  (∀ (d N K : ℕ) (p : Fin N → ℝ), (∀ k, 0 ≤ p k) → (∑ k, p k = 1) → 0 < K →
    ∀ v : Fin N → Vec d, expectI p (fun s : Fin K → Fin N => sampleI v s) = weightedMean p v) ∧
  (∀ (d N K : ℕ), 1 < N → 0 < K → K < N → ∀ v : Fin N → Vec d,
    expectII K (fun s => sampleII K v s) = weightedMean (fun _ => 1 / (N : ℝ)) v)

def claim_9 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (prob : Measure Ω) [IsProbabilityMeasure prob]
    (d N K : ℕ) (P : Problem d N) (R : FedProcess Ω d N K), NoiseLaw P R prob → 0 < K →
    ∀ scheme : ℕ, (scheme = 1 ∨ scheme = 2) → RunLaw P R prob scheme →
      (scheme = 2 → K < N ∧ 1 < N ∧ ∀ k, P.p k = 1 / (N : ℝ)) →
      (∀ s, 0 ≤ R.eta s) → Antitone R.eta → (∀ s, R.eta s ≤ 2 * R.eta (s+R.E)) →
      ∀ (G : ℝ) (t : ℕ), 1 ≤ t → Sync R.E (t+1) →
        (∀ s k, 1 ≤ s → s ≤ t → (∫ ω, ‖R.g s k ω‖^2 ∂prob) ≤ G^2) →
        ∀ᵐ ω ∂prob, (if scheme = 1 then expectI P.p (fun s : Fin K → Fin N => ‖vbar P R t ω - sampleI (vlocal R t ω) s‖^2)
          else expectII K (fun s => ‖vbar P R t ω - sampleII K (vlocal R t ω) s‖^2)) ≤
        (if scheme = 1 then 1 else ((N : ℝ)-K)/((N : ℝ)-1)) * (4 / (K : ℝ)) * R.eta t ^ 2 * (R.E : ℝ)^2 * G^2

noncomputable def triA (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0
noncomputable def blockB (N p : ℕ) (k : ℕ) : Matrix (Fin (N*p+1)) (Fin (N*p+1)) ℝ := fun i j =>
  if i = j then if i.val = k*p ∨ i.val = (k+1)*p then 1 else if k*p < i.val ∧ i.val < (k+1)*p then 2 else 0
  else if (i.val+1 = j.val ∨ j.val+1 = i.val) ∧ k*p ≤ i.val ∧ i.val ≤ (k+1)*p ∧ k*p ≤ j.val ∧ j.val ≤ (k+1)*p then -1 else 0
noncomputable def blockA (N p : ℕ) (k : ℕ) : Matrix (Fin (N*p+1)) (Fin (N*p+1)) ℝ := fun i j => blockB N p k i j + (if k = 0 ∧ i.val = 0 ∧ j.val = 0 then 1 else 0) + (if k+1 = N ∧ i.val = N*p ∧ j.val = N*p then 1 else 0)
noncomputable def rhs (n : ℕ) : Fin n → ℝ := fun i => if i.val = 0 then 1 else 0
noncomputable def printedW (N p : ℕ) : Fin (N*p+1) → ℝ := fun i => 1 - ((i.val : ℝ)+1) / ((N : ℝ)*p+2)
noncomputable def paddedW (N p : ℕ) : Fin (N*p+1) → ℝ := fun i => if i.val ≤ p then 1 else 0
noncomputable def euclidNorm {n} (x : Fin n → ℝ) : ℝ := ‖WithLp.toLp 2 x‖
noncomputable def quadF (N p : ℕ) (mu : ℝ) (x : Fin (N*p+1) → ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) * ((∑ i, x i * ((triA (N*p+1)).mulVec x) i) - 2 * ∑ i, rhs (N*p+1) i * x i) + mu / 2 * ∑ i, x i ^ 2
noncomputable def quadStep (N p : ℕ) (mu eta : ℝ) (k : Fin N) (x : Fin (N*p+1) → ℝ) : Fin (N*p+1) → ℝ := fun i => x i - eta * (((blockA N p k).mulVec x) i + mu * x i - if k.val = 0 then rhs (N*p+1) i else 0)
noncomputable def quadRound (N p E : ℕ) (mu eta : ℝ) (x : Fin (N*p+1) → ℝ) : Fin (N*p+1) → ℝ := fun i => (1 / (N : ℝ)) * ∑ k : Fin N, ((quadStep N p mu eta k)^[E] x) i

def QuadBias (N p E : ℕ) (mu : ℝ) : Prop :=
  ∃ eta0 : ℝ, 0 < eta0 ∧ ∀ eta : ℝ, 0 < eta → eta < eta0 →
    ∃ w limit : Fin (N*p+1) → ℝ, IsMinOn (quadF N p mu) Set.univ w ∧
      (∀ x, Tendsto (fun t : ℕ => (quadRound N p E mu eta)^[t] x) atTop (𝓝 limit)) ∧
      ((E : ℝ)-1) * eta / 16 * euclidNorm ((blockA N p 0).mulVec ((blockA N p 1).mulVec w)) ≤ euclidNorm (limit-w)

def claim_10 : Prop :=
  ∀ N p : ℕ, 1 < N → 1 < p → ∀ mu : ℝ, 0 < mu →
    (∀ E : ℕ, 1 < E → QuadBias N p E mu) ∧
    ∃ eta0 : ℝ, 0 < eta0 ∧ ∀ eta : ℝ, 0 < eta → eta < eta0 → ∃ w,
      IsMinOn (quadF N p mu) Set.univ w ∧ ∀ x, Tendsto (fun t : ℕ => (quadRound N p 1 mu eta)^[t] x) atTop (𝓝 w)

def claim_11 : Prop :=
  ∀ N p : ℕ, 1 < N → 1 < p → ∀ mu : ℝ, 0 < mu →
  (∀ k : Fin N, (blockA N p k).PosSemidef ∧ ∀ x, euclidNorm ((blockA N p k).mulVec x) ≤ 4 * euclidNorm x) ∧
  (∀ k : Fin N, (blockA N p k).rank = if k.val = 0 ∨ k.val+1 = N then p+1 else p) ∧
  (∃ X : (k : Fin N) → Matrix (Fin ((blockA N p k).rank)) (Fin (N*p+1)) ℝ,
    (∀ k : Fin N, blockA N p k = (X k).transpose * X k ∧ ∀ r i, i.val < k.val*p ∨ (k.val+1)*p < i.val → X k r i = 0) ∧
    (∑ k : Fin N, (blockA N p k).rank) = N*p+2 ∧
    triA (N*p+1) = ∑ k : Fin N, blockA N p k ∧
    triA (N*p+1) = (Matrix.of (fun (r : (k : Fin N) × Fin ((blockA N p k).rank)) i => X r.1 r.2 i)).transpose * Matrix.of (fun (r : (k : Fin N) × Fin ((blockA N p k).rank)) i => X r.1 r.2 i)) ∧
  (printedW N p = (triA (N*p+1))⁻¹.mulVec (rhs (N*p+1)) ∧
    IsMinOn (quadF N p mu) Set.univ (printedW N p) ∧
    (blockA N p 0).mulVec (paddedW N p) = rhs (N*p+1))

def claim_12 : Prop :=
  ∀ N p : ℕ, 1 < N → 1 < p → ∀ mu : ℝ, 0 < mu → ∀ E : ℕ, 1 < E → QuadBias N p E mu

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  have hm := (h 2 2 (by norm_num) (by norm_num) 1 (by norm_num)).2.2.2.2.1
  have hz := hm (Set.mem_univ (0 : Fin (2*2+1) → ℝ))
  norm_num [quadF, printedW, triA, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hz

theorem prove_claim_6 : claim_6 := by
  intro Ω m prob hp d N K P R h t sigma hb
  classical
  have hi (i j : Fin N) : Integrable (fun ω => P.p i * P.p j * inner ℝ (noise P R t i ω) (noise P R t j ω)) prob :=
    (h.inner_integrable t i j).const_mul _
  have he : (fun ω => ‖gnoise P R t ω‖^2) = (fun ω => ∑ i, ∑ j, P.p i * P.p j * inner ℝ (noise P R t i ω) (noise P R t j ω)) := by
    funext ω
    simp only [gnoise, weightedMean, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [real_inner_comm (noise P R t j ω) (noise P R t i ω)]
    ring
  rw [he, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul]
  have hd (i : Fin N) : (∑ j, P.p i * P.p j * ∫ ω, inner ℝ (noise P R t i ω) (noise P R t j ω) ∂prob) = P.p i ^ 2 * ∫ ω, ‖noise P R t i ω‖^2 ∂prob := by
    rw [Finset.sum_eq_single i]
    · simp [pow_two]
    · intro j hj hji
      rw [h.orthogonal t i j (Ne.symm hji)]
      ring
    · simp
  simp_rw [hd]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _))

theorem product_marginal {N K : ℕ} (p : Fin N → ℝ) (hp : ∑ k, p k = 1) (j : Fin K) (f : Fin N → ℝ) :
    (∑ s : Fin K → Fin N, (∏ i, p (s i)) * f (s j)) = ∑ k, p k * f k := by
  classical
  have hprod (s : Fin K → Fin N) : (∏ i, p (s i) * (if i = j then f (s i) else 1)) = (∏ i, p (s i)) * f (s j) := by
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [← hprod]
  have h := Finset.prod_univ_sum (fun _ : Fin K => (Finset.univ : Finset (Fin N))) (fun i k => p k * (if i = j then f k else 1))
  simp only [Fintype.piFinset_univ] at h
  rw [← h]
  have hi (i : Fin K) : (∑ k, p k * (if i = j then f k else 1)) = if i = j then ∑ k, p k * f k else 1 := by
    split_ifs with hij <;> simp [hp]
  simp_rw [hi]
  simp

theorem samplingI_unbiased {d N K : ℕ} (p : Fin N → ℝ) (hp : ∑ k, p k = 1) (hK : 0 < K) (v : Fin N → Vec d) :
    expectI p (fun s : Fin K → Fin N => sampleI v s) = weightedMean p v := by
  classical
  apply PiLp.ext
  intro a
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hK
  simp only [expectI, sampleI, weightedMean, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ s : Fin K → Fin N, (∏ j, p (s j)) * ((1 / (K : ℝ)) * ∑ j, v (s j) a)) = ∑ k, p k * v k a
  calc
    _ = (1 / (K : ℝ)) * ∑ j : Fin K, ∑ s : Fin K → Fin N, (∏ i, p (s i)) * v (s j) a := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro s hs
      ring
    _ = _ := by
      have hh (j : Fin K) := product_marginal p hp j (fun k => v k a)
      simp_rw [hh]
      simp [hK0]

theorem subset_incidence {N K : ℕ} (hK : 0 < K) (f : Fin N → ℝ) :
    (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard K, ∑ j ∈ s, f j) = ((N-1).choose (K-1) : ℝ) * ∑ j, f j := by
  classical
  calc
    _ = ∑ j : Fin N, ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard K, if j ∈ s then f j else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      simp
    _ = _ := by
      simp_rw [← Finset.sum_filter]
      have hc (j : Fin N) : (((Finset.univ : Finset (Fin N)).powersetCard K).filter (fun s => j ∈ s)).card = (N-1).choose (K-1) := by
        have h := Finset.card_filter_powersetCard_subset ({j} : Finset (Fin N)) Finset.univ K (Finset.subset_univ _) (by simpa using (Nat.succ_le_of_lt hK))
        simpa using h
      simp only [Finset.sum_const, nsmul_eq_mul, hc]
      rw [Finset.mul_sum]

theorem samplingII_unbiased {d N K : ℕ} (hN : 1 < N) (hK : 0 < K) (hKN : K < N) (v : Fin N → Vec d) :
    expectII K (fun s => sampleII K v s) = weightedMean (fun _ => 1 / (N : ℝ)) v := by
  classical
  apply PiLp.ext
  intro a
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hc : (N.choose K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : K ≤ N)))
  have hm : (N : ℝ) * ((N-1).choose (K-1) : ℝ) = (N.choose K : ℝ) * K := by
    have h := Nat.add_one_mul_choose_eq (N-1) (K-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel (by omega : 1 ≤ K)] at h
    exact_mod_cast h
  simp only [expectII, sampleII, weightedMean, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (1 / (((Finset.univ : Finset (Fin N)).powersetCard K).card : ℝ)) * (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard K, (1 / (K : ℝ)) * ∑ j ∈ s, v j a) = ∑ k, (1 / (N : ℝ)) * v k a
  rw [← Finset.mul_sum, subset_incidence hK, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * ∑ j, v j a) hm]

theorem prove_claim_8 : claim_8 := by
  constructor
  · intro d N K p _ hp hK v
    exact samplingI_unbiased p hp hK v
  · intro d N K hN hK hKN v
    exact samplingII_unbiased hN hK hKN v

theorem counterexample_linear_system : (triA 5).mulVec (printedW 2 2) = rhs 5 := by
  funext i
  fin_cases i <;> norm_num [triA, printedW, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem counterexample_objective_value : quadF 2 2 1 (printedW 2 2) = 40 / 72 := by
  norm_num [quadF, printedW, triA, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem finite_moment_gap :
    (1 / 100 : ℝ) * 5 + (1 / 100 : ℝ) * (-5) + (98 / 100 : ℝ) * 0 = 0 ∧
    (1 / 100 : ℝ) * 5^2 + (1 / 100 : ℝ) * (-5)^2 + (98 / 100 : ℝ) * 0^2 ≤ 1 ∧
    ((-5 : ℝ)^2 + 5^2) / 2 > (4 / 1 : ℝ) * 1^2 * 2^2 * 1^2 := by
  norm_num

theorem reciprocal_step (x v a b : ℝ) (hx : 2 ≤ x) (hv : 0 ≤ v)
    (ha : a ≤ v / (x-1)) (hb : b ≤ v / x^2) :
    (1-2/x) * a + b ≤ v / x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hc : 0 ≤ 1-2/x := sub_nonneg.mpr ((div_le_one hx0).mpr hx)
  calc
    _ ≤ (1-2/x) * (v/(x-1)) + v/x^2 := add_le_add (mul_le_mul_of_nonneg_left ha hc) hb
    _ = v/x - v/(x^2*(x-1)) := by field_simp; ring
    _ ≤ v/x := sub_le_self _ (div_nonneg hv (mul_nonneg (sq_nonneg _) hx1.le))

theorem rate_induction (delta : ℕ → ℝ) (g v b : ℝ) (hg : 2 ≤ g) (hv : 0 ≤ v)
    (hb : b ≤ v) (hinit : g * delta 1 ≤ v)
    (hstep : ∀ t : ℕ, 1 ≤ t → delta (t+1) ≤ (1-2/(g+t)) * delta t + b/(g+t)^2) :
    ∀ n : ℕ, delta (n+1) ≤ v / (g+n) := by
  intro n
  induction n with
  | zero =>
      simp only [Nat.cast_zero, add_zero]
      apply (le_div_iff₀ (by linarith : 0 < g)).mpr
      nlinarith [hinit]
  | succ n ih =>
      have hx : 2 ≤ g + ((n+1 : ℕ) : ℝ) := by have hn := Nat.cast_nonneg (α := ℝ) (n+1); linarith
      have ha : delta (n+1) ≤ v / (g + ((n+1 : ℕ) : ℝ)-1) := by
        have he : g + ((n+1 : ℕ) : ℝ)-1 = g+n := by push_cast; ring
        rw [he]
        exact ih
      have hbt : b / (g + ((n+1 : ℕ) : ℝ))^2 ≤ v / (g + ((n+1 : ℕ) : ℝ))^2 :=
        div_le_div_of_nonneg_right hb (sq_nonneg _)
      exact (hstep (n+1) (by omega)).trans (reciprocal_step _ _ _ _ hx hv ha hbt)

theorem local_gradient_bound {d N : ℕ} (P : Problem d N) (k : Fin N) (x : Vec d) :
    ‖gradient (P.F k) x‖^2 ≤ 2 * P.L * (P.F k x - P.F k (P.localMin k)) := by
  let g := gradient (P.F k) x
  have hs := P.smooth k x (x - (1 / P.L) • g)
  have hm := P.local_minimal k (Set.mem_univ (x - (1 / P.L) • g))
  have hn : ‖(1 / P.L) • g‖^2 = (1 / P.L)^2 * ‖g‖^2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [sub_sub_cancel_left, inner_neg_right, inner_smul_right,
    norm_neg] at hs
  change P.F k (x - (1 / P.L) • g) ≤ P.F k x + -((1 / P.L) * inner ℝ g g) + P.L / 2 * ‖(1 / P.L) • g‖^2 at hs
  rw [real_inner_self_eq_norm_sq, hn] at hs
  have hL := P.L_pos
  have he : P.L / 2 * ((1 / P.L)^2 * ‖g‖^2) = (1 / (2 * P.L)) * ‖g‖^2 := by
    field_simp
  rw [he] at hs
  have hh : (1 / (2 * P.L)) * ‖g‖^2 ≤ P.F k x - P.F k (P.localMin k) := by
    have hdiv : (1 / P.L) * ‖g‖^2 = 2 * ((1 / (2 * P.L)) * ‖g‖^2) := by field_simp
    rw [hdiv] at hs
    change P.F k (P.localMin k) ≤ P.F k (x - (1 / P.L) • g) at hm
    linarith
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * P.L by positivity)
  have hc : 2 * P.L * ((1 / (2 * P.L)) * ‖g‖^2) = ‖g‖^2 := by
    field_simp
  rw [hc] at hh'
  exact hh'

theorem weighted_variance_identity {d N : ℕ} (p : Fin N → ℝ)
    (hp : ∑ k, p k = 1) (x : Fin N → Vec d) (z : Vec d) :
    (∑ k, p k * ‖weightedMean p x - x k‖^2) =
      (∑ k, p k * ‖x k - z‖^2) - ‖weightedMean p x - z‖^2 := by
  have hm : ∑ k, p k * inner ℝ (weightedMean p x) (x k) =
      ‖weightedMean p x‖^2 := by
    simp only [← inner_smul_right, ← inner_sum]
    exact real_inner_self_eq_norm_sq (weightedMean p x)
  have hz : ∑ k, p k * inner ℝ (x k) z = inner ℝ (weightedMean p x) z := by
    simp only [← real_inner_smul_left, ← sum_inner]
    rfl
  have hm' : ∑ k, p k * (2 * inner ℝ (weightedMean p x) (x k)) = 2 * ‖weightedMean p x‖^2 := by
    rw [← hm, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  have hz' : ∑ k, p k * (2 * inner ℝ (x k) z) = 2 * inner ℝ (weightedMean p x) z := by
    rw [← hz, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  simp only [norm_sub_sq_real, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul, hm', hz']
  ring

theorem norm_sum_sq_bound {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Vec d) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun i _ => norm_nonneg _))).mpr
    (norm_sum_le s f)).trans h

theorem last_sync_arithmetic (E t : ℕ) (hE : 0 < E) (ht : 1 ≤ t) :
    let a := if t < E then 1 else (t / E) * E
    1 ≤ a ∧ a ≤ t ∧ t - a ≤ E - 1 ∧ t ≤ a + E ∧
      (a = 1 ∨ Sync E a) ∧ ∀ s, a ≤ s → s < t → ¬ Sync E (s+1) := by
  dsimp
  split_ifs with h
  · refine ⟨by omega, ht, by omega, by omega, Or.inl rfl, ?_⟩
    intro s hs hst hsync
    have hh := Nat.le_of_dvd (by omega : 0 < s+1) hsync.2
    omega
  · have hEt : E ≤ t := by omega
    have hq : 0 < t / E := Nat.div_pos hEt hE
    have ha : 0 < t / E * E := Nat.mul_pos hq hE
    have hle := Nat.div_mul_le_self t E
    have hrem := Nat.mod_lt t hE
    have heq := Nat.mod_add_div t E
    rw [Nat.mul_comm E (t / E)] at heq
    have hd : E ∣ t / E * E := dvd_mul_left E (t / E)
    refine ⟨ha, hle, by omega, by omega, Or.inr ⟨ha, hd⟩, ?_⟩
    intro s hs hst hsync
    have hdif : E ∣ (s+1) - t / E * E := Nat.dvd_sub hsync.2 hd
    have hh := Nat.le_of_dvd (by omega : 0 < (s+1) - t / E * E) hdif
    omega

theorem synchronized_models {Ω d N K} [MeasurableSpace Ω] (prob : Measure Ω)
    (P : Problem d N) (R : FedProcess Ω d N K) (scheme : ℕ)
    (h : RunLaw P R prob scheme) (a : ℕ) (ha : 1 ≤ a) (hs : a = 1 ∨ Sync R.E a) :
    ∀ i j, R.w a i =ᵐ[prob] R.w a j := by
  intro i j
  rcases hs with rfl | hs
  · exact h.initial i j
  by_cases h1 : a = 1
  · subst a; exact h.initial i j
  have he : a - 1 + 1 = a := by omega
  have hi := h.update (a-1) (by omega) i
  have hj := h.update (a-1) (by omega) j
  rw [he] at hi hj
  filter_upwards [hi, hj] with ω hi hj
  simp only [hi, hj, ite_eq_left hs]

theorem local_trajectory {Ω d N K} [MeasurableSpace Ω] (prob : Measure Ω)
    (P : Problem d N) (R : FedProcess Ω d N K) (scheme : ℕ)
    (h : RunLaw P R prob scheme) (a t : ℕ) (ha : 1 ≤ a) (hat : a ≤ t)
    (hs : ∀ s, a ≤ s → s < t → ¬ Sync R.E (s+1)) (k : Fin N) :
    (fun ω => R.w t k ω - R.w a k ω) =ᵐ[prob]
      (fun ω => -(∑ s ∈ Finset.Ico a t, R.eta s • R.g s k ω)) := by
  have hu : ∀ᵐ ω ∂prob, ∀ s ∈ Finset.Ico a t,
      R.w (s+1) k ω - R.w s k ω = -(R.eta s • R.g s k ω) := by
    apply (ae_all_iff.mpr (fun s => ?_))
    by_cases hm : s ∈ Finset.Ico a t
    · have hm' := Finset.mem_Ico.mp hm
      filter_upwards [h.update s (by omega) k] with ω hw
      rw [ite_eq_right (hs s hm'.1 hm'.2)] at hw
      simp only [vlocal] at hw
      simp [hw]
    · exact Filter.Eventually.of_forall (fun _ hmem => (hm hmem).elim)
  filter_upwards [hu] with ω hu
  have he := Finset.sum_Ico_sub (fun s => R.w s k ω) hat
  rw [← he]
  rw [Finset.sum_congr rfl hu, Finset.sum_neg_distrib]

theorem dispersion_bound_from_one {Ω d N K} [MeasurableSpace Ω] (prob : Measure Ω)
    [IsProbabilityMeasure prob] (P : Problem d N) (R : FedProcess Ω d N K)
    (hn : NoiseLaw P R prob) (scheme : ℕ) (hr : RunLaw P R prob scheme)
    (he_nonneg : ∀ t, 1 ≤ t → 0 ≤ R.eta t)
    (he_anti : ∀ s t, 1 ≤ s → s ≤ t → R.eta t ≤ R.eta s)
    (he_double : ∀ t, 1 ≤ t → R.eta t ≤ 2 * R.eta (t + R.E))
    (G : ℝ) (t : ℕ) (ht : 1 ≤ t)
    (hb : ∀ s k, 1 ≤ s → s < t → (∫ ω, ‖R.g s k ω‖^2 ∂prob) ≤ G^2) :
    (∫ ω, dispersion P R t ω ∂prob) ≤ 4 * R.eta t ^ 2 * ((R.E : ℝ)-1)^2 * G^2 := by
  classical
  let a := if t < R.E then 1 else (t / R.E) * R.E
  obtain ⟨ha, hat, hlen, hend, hsync, hnosync⟩ := last_sync_arithmetic R.E t R.E_pos ht
  change 1 ≤ a at ha
  change a ≤ t at hat
  change t - a ≤ R.E - 1 at hlen
  change t ≤ a + R.E at hend
  change a = 1 ∨ Sync R.E a at hsync
  change ∀ s, a ≤ s → s < t → ¬ Sync R.E (s+1) at hnosync
  have heta (s : ℕ) (hs : s ∈ Finset.Ico a t) : R.eta s ≤ 2 * R.eta t := by
    have hs' := Finset.mem_Ico.mp hs
    exact (he_anti a s ha hs'.1).trans ((he_double a ha).trans (mul_le_mul_of_nonneg_left (he_anti t (a + R.E) ht hend) (by norm_num)))
  have hmean : ∀ u, MemLp (wbar P R u) 2 prob := by
    intro u
    change MemLp (fun ω => ∑ k, P.p k • R.w u k ω) 2 prob
    apply memLp_finsetSum
    intro k hk
    exact (hn.w_L2 u k).const_smul (P.p k)
  have hdisp : Integrable (dispersion P R t) prob := by
    exact integrable_finsetSum _ (fun k _ => (((hmean t).sub (hn.w_L2 t k)).integrable_norm_pow (by norm_num)).const_mul _)
  have hN : 0 < N := by
    by_contra h
    have hz : N = 0 := by omega
    have hh := P.p_sum
    subst N
    simp at hh
  let k0 : Fin N := ⟨0, hN⟩
  have hw := synchronized_models prob P R scheme hr a ha hsync
  have htraj := fun k => local_trajectory prob P R scheme hr a t ha hat hnosync k
  have hae : ∀ᵐ ω ∂prob, ∀ k, R.w a k ω = R.w a k0 ω ∧
      R.w t k ω - R.w a k ω = -(∑ s ∈ Finset.Ico a t, R.eta s • R.g s k ω) := by
    exact ae_all_iff.mpr (fun k => (hw k k0).and (htraj k))
  have hpoint : ∀ᵐ ω ∂prob, dispersion P R t ω ≤
      ∑ k, P.p k * ((t-a : ℕ) : ℝ) * ∑ s ∈ Finset.Ico a t, (2 * R.eta t)^2 * ‖R.g s k ω‖^2 := by
    filter_upwards [hae] with ω hw
    have hv := weighted_variance_identity P.p P.p_sum (fun k => R.w t k ω) (R.w a k0 ω)
    calc
      dispersion P R t ω ≤ ∑ k, P.p k * ‖R.w t k ω - R.w a k0 ω‖^2 := by
        change (∑ k, P.p k * ‖weightedMean P.p (fun k => R.w t k ω) - R.w t k ω‖^2) ≤ _
        rw [hv]
        exact sub_le_self _ (sq_nonneg _)
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [← (hw k).1, (hw k).2, norm_neg]
        have hs := norm_sum_sq_bound (Finset.Ico a t) (fun s => R.eta s • R.g s k ω)
        rw [Nat.card_Ico] at hs
        calc
          _ ≤ P.p k * (((t-a : ℕ) : ℝ) * ∑ s ∈ Finset.Ico a t, ‖R.eta s • R.g s k ω‖^2) :=
            mul_le_mul_of_nonneg_left hs (P.p_nonneg k)
          _ ≤ _ := by
            simp only [← mul_assoc]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (P.p_nonneg k) (Nat.cast_nonneg _))
            apply Finset.sum_le_sum
            intro s hs
            rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (he_nonneg s (by have := (Finset.mem_Ico.mp hs).1; omega)) (heta s hs) 2) (sq_nonneg _)
  have hgi (s : ℕ) (k : Fin N) : Integrable (fun ω => ‖R.g s k ω‖^2) prob :=
    (hn.g_L2 s k).integrable_norm_pow (by norm_num)
  have hri : Integrable (fun ω => ∑ k, P.p k * ((t-a : ℕ) : ℝ) *
      ∑ s ∈ Finset.Ico a t, (2 * R.eta t)^2 * ‖R.g s k ω‖^2) prob := by
    exact integrable_finsetSum _ (fun k _ =>
      (integrable_finsetSum _ (fun s _ => (hgi s k).const_mul _)).const_mul _)
  have hi := integral_mono_ae hdisp hri hpoint
  have hcalc : (∫ ω, (∑ k, P.p k * ((t-a : ℕ) : ℝ) *
      ∑ s ∈ Finset.Ico a t, (2 * R.eta t)^2 * ‖R.g s k ω‖^2) ∂prob) ≤
      4 * R.eta t ^ 2 * (((t-a : ℕ) : ℝ))^2 * G^2 := by
    rw [integral_finsetSum _ (fun k _ =>
      (integrable_finsetSum _ (fun s _ => (hgi s k).const_mul _)).const_mul _)]
    simp_rw [integral_const_mul, integral_finsetSum _ (fun s _ => (hgi s _).const_mul _), integral_const_mul]
    calc
      _ ≤ ∑ k, P.p k * ((t-a : ℕ) : ℝ) * ∑ s ∈ Finset.Ico a t, (2 * R.eta t)^2 * G^2 := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (P.p_nonneg _) (Nat.cast_nonneg _))
        apply Finset.sum_le_sum
        intro s hs
        have hs' := Finset.mem_Ico.mp hs
        exact mul_le_mul_of_nonneg_left (hb s k (by omega) hs'.2) (sq_nonneg _)
      _ = _ := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        rw [← Finset.sum_mul, ← Finset.sum_mul, P.p_sum]
        ring
  have hcast : (((t-a : ℕ) : ℝ)) ≤ (R.E : ℝ) - 1 := by
    have hh : ((t-a : ℕ) : ℝ) ≤ ((R.E-1 : ℕ) : ℝ) := by exact_mod_cast hlen
    simpa only [Nat.cast_sub (Nat.succ_le_of_lt R.E_pos), Nat.cast_one] using hh
  exact hi.trans (hcalc.trans (by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg G)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 2) (by positivity)))

theorem prove_claim_7 : claim_7 := by
  intro Ω m prob hp d N K P R hn scheme hr he_nonneg he_anti he_double G t ht hb
  exact dispersion_bound_from_one prob P R hn scheme hr (fun t _ => he_nonneg t)
    (fun s t _ hst => he_anti hst) (fun t _ => he_double t) G t ht hb

theorem gap_nonneg {d N} (P : Problem d N) : 0 ≤ gap P := by
  unfold gap globalF
  apply sub_nonneg.mpr
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
    (P.local_minimal k (Set.mem_univ _)) (P.p_nonneg k))

theorem weighted_mean_sq_le {d N} (P : Problem d N) (x : Fin N → Vec d) :
    ‖weightedMean P.p x‖^2 ≤ ∑ k, P.p k * ‖x k‖^2 := by
  have hv := weighted_variance_identity P.p P.p_sum x 0
  simp only [sub_zero] at hv
  have hn : 0 ≤ ∑ k, P.p k * ‖weightedMean P.p x - x k‖^2 :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (P.p_nonneg k) (sq_nonneg _))
  linarith

set_option maxHeartbeats 1200000 in
theorem deterministic_descent {d N} (P : Problem d N) (x : Fin N → Vec d)
    (eta : ℝ) (heta : 0 < eta) (hsmall : eta ≤ 1 / (4 * P.L)) :
    ‖weightedMean P.p x - P.optimum - eta •
      weightedMean P.p (fun k => gradient (P.F k) (x k))‖^2 ≤
      (1-eta*P.mu) * ‖weightedMean P.p x - P.optimum‖^2 +
        6 * P.L * eta^2 * gap P + 2 * ∑ k, P.p k * ‖weightedMean P.p x - x k‖^2 := by
  classical
  let w := weightedMean P.p x
  let g := fun k => gradient (P.F k) (x k)
  let D := ∑ k, P.p k * ‖w - x k‖^2
  let A := ∑ k, P.p k * (P.F k (x k) - P.F k P.optimum)
  let B := globalF P w - globalF P P.optimum
  have hL := P.L_pos
  have hmu := P.mu_pos
  have hsmall' : eta * P.L ≤ 1/4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * P.L by positivity)).mp hsmall
    nlinarith
  have hD : 0 ≤ D := Finset.sum_nonneg (fun k _ => mul_nonneg (P.p_nonneg k) (sq_nonneg _))
  have hB : 0 ≤ B := sub_nonneg.mpr (P.global_minimal (Set.mem_univ w))
  have hgap := gap_nonneg P
  have hlocal (k : Fin N) :
      -2*eta * inner ℝ (w-P.optimum) (g k) + eta^2 * ‖g k‖^2 ≤
      ‖w-x k‖^2 - eta*P.mu*‖x k-P.optimum‖^2 +
        4*P.L*eta^2*(P.F k (x k)-P.F k (P.localMin k)) -
        2*eta*(P.F k (x k)-P.F k P.optimum) := by
    have hc := P.convex k (x k) P.optimum
    have hg := local_gradient_bound P k (x k)
    have hy := sq_nonneg ‖w-x k + eta • g k‖
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs] at hy
    have hi : inner ℝ (w-P.optimum) (g k) =
        inner ℝ (w-x k) (g k) + inner ℝ (x k-P.optimum) (g k) := by
      rw [← inner_add_left]; congr 1; abel
    have hc' : P.F k (x k) - inner ℝ (x k-P.optimum) (g k) +
        P.mu/2 * ‖x k-P.optimum‖^2 ≤ P.F k P.optimum := by
      convert hc using 1
      rw [real_inner_comm, ← neg_sub P.optimum (x k), inner_neg_right, norm_neg]
      dsimp [g]
      ring
    have hcm := mul_le_mul_of_nonneg_left hc' (show 0 ≤ 2*eta by positivity)
    have hgm := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*eta^2 by positivity)
    change ‖g k‖^2 ≤ _ at hg
    change 2*eta^2*‖g k‖^2 ≤ _ at hgm
    rw [hi]
    nlinarith
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hlocal k) (P.p_nonneg k))
  have hgrad := weighted_mean_sq_le P g
  have hgrad' := mul_le_mul_of_nonneg_left hgrad (sq_nonneg eta)
  have hv := weighted_variance_identity P.p P.p_sum x P.optimum
  have hi : inner ℝ (w-P.optimum) (weightedMean P.p g) =
      ∑ k, P.p k * inner ℝ (w-P.optimum) (g k) := by
    simp only [weightedMean, inner_sum, inner_smul_right]
  have hf : (∑ k, P.p k * (P.F k (x k)-P.F k (P.localMin k))) = A + gap P := by
    dsimp [A, gap, globalF]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hsum' : -2*eta * inner ℝ (w-P.optimum) (weightedMean P.p g) +
      eta^2 * (∑ k, P.p k * ‖g k‖^2) ≤
      D - eta*P.mu*(D+‖w-P.optimum‖^2) + 4*P.L*eta^2*(A+gap P) - 2*eta*A := by
    rw [hi, ← hf]
    have hv' : D + ‖w-P.optimum‖^2 = ∑ k, P.p k * ‖x k-P.optimum‖^2 := by
      change D = (∑ k, P.p k * ‖x k-P.optimum‖^2) - ‖w-P.optimum‖^2 at hv
      linarith
    rw [hv']
    dsimp [D, A]
    simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_add, mul_sub] at hsum ⊢
    convert hsum using 1 <;> ring_nf
  have hbase : ‖w-P.optimum-eta • weightedMean P.p g‖^2 ≤
      (1-eta*P.mu)*‖w-P.optimum‖^2 + D +
        (4*P.L*eta^2-2*eta)*A + 4*P.L*eta^2*gap P := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
    have hneg : 0 ≤ eta*P.mu*D := by positivity
    nlinarith [hsum', hgrad']
  have hother (k : Fin N) :
      2*eta*(P.F k (x k)-P.F k P.optimum) ≥
      2*eta*(1-eta*P.L)*(P.F k w-P.F k P.optimum) -
        2*eta^2*P.L*(P.F k P.optimum-P.F k (P.localMin k)) - ‖w-x k‖^2 := by
    have hc := P.convex k w (x k)
    rw [real_inner_comm (x k-w) (gradient (P.F k) w)] at hc
    have hg := local_gradient_bound P k w
    have hy := sq_nonneg ‖x k-w + eta • gradient (P.F k) w‖
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs] at hy
    have hcm := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*eta by positivity)
    have hgm := mul_le_mul_of_nonneg_left hg (sq_nonneg eta)
    rw [norm_sub_rev w (x k)]
    have hn : 0 ≤ eta*P.mu*‖x k-w‖^2 := by positivity
    nlinarith
  have hother_sum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hother k) (P.p_nonneg k))
  have hA : 2*eta*A ≥ 2*eta*(1-eta*P.L)*B - 2*eta^2*P.L*gap P - D := by
    dsimp [A, B, D, gap, globalF] at hother_sum ⊢
    simp only [Finset.mul_sum, Finset.sum_sub_distrib,
      mul_sub] at hother_sum ⊢
    convert hother_sum using 1 <;> ring_nf
  have hq : 0 ≤ 1-2*eta*P.L := by nlinarith
  have hq1 : 1-2*eta*P.L ≤ 1 := by nlinarith [mul_pos heta hL]
  have hAm := mul_le_mul_of_nonneg_left hA hq
  have hBd : 0 ≤ (1-2*eta*P.L) * (2*eta*(1-eta*P.L)*B) :=
    mul_nonneg hq (mul_nonneg (by nlinarith : 0 ≤ 2*eta*(1-eta*P.L)) hB)
  have hDd : (1-2*eta*P.L)*D ≤ D := mul_le_of_le_one_left hD hq1
  have hGd : (1-2*eta*P.L)*(2*eta^2*P.L*gap P) ≤ 2*eta^2*P.L*gap P :=
    mul_le_of_le_one_left (by positivity) hq1
  change ‖w-P.optimum-eta • weightedMean P.p g‖^2 ≤ _
  change _ ≤ (1-eta*P.mu)*‖w-P.optimum‖^2 + 6*P.L*eta^2*gap P + 2*D
  nlinarith [hbase, hAm, hBd, hDd, hGd]

theorem l2_inner_integrable {Ω d} [MeasurableSpace Ω] (prob : Measure Ω)
    {f g : Ω → Vec d} (hf : MemLp f 2 prob) (hg : MemLp g 2 prob) :
    Integrable (fun ω => inner ℝ (f ω) (g ω)) prob := by
  have hi := (((hf.add hg).integrable_norm_pow (by norm_num)).sub
    (hf.integrable_norm_pow (by norm_num))).sub (hg.integrable_norm_pow (by norm_num))
  apply (hi.div_const 2).congr
  exact Filter.Eventually.of_forall (fun ω => by
    change (‖f ω + g ω‖^2 - ‖f ω‖^2 - ‖g ω‖^2)/2 = _
    rw [norm_add_sq_real]; ring)

theorem conditional_inner_zero {Ω d} [mΩ : MeasurableSpace Ω] (prob : Measure Ω)
    [IsProbabilityMeasure prob] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    {f g : Ω → Vec d} (hf : AEStronglyMeasurable[m] f prob)
    (hf2 : MemLp f 2 prob) (hg2 : MemLp g 2 prob)
    (hg : prob[g | m] =ᵐ[prob] 0) : (∫ ω, inner ℝ (f ω) (g ω) ∂prob) = 0 := by
  let : MeasurableSpace Ω := mΩ
  have hi := l2_inner_integrable prob hf2 hg2
  have hc := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hf hi
    (hg2.integrable (by norm_num))
  rw [← integral_condExp hm (f := fun ω => inner ℝ (f ω) (g ω))]
  have hz : prob[(fun ω => inner ℝ (f ω) (g ω)) | m] =ᵐ[prob] 0 := by
    filter_upwards [hc, hg] with ω hc hg
    change prob[(fun ω => inner ℝ (f ω) (g ω)) | m] ω = inner ℝ (f ω) (prob[g | m] ω) at hc
    simpa only [Pi.zero_apply, hg, inner_zero_right] using hc
  exact integral_eq_zero_of_ae hz

set_option maxHeartbeats 800000 in
theorem prove_claim_5 : claim_5 := by
  intro Ω m prob hp d N K P R h t heta hsmall
  classical
  let gb : Ω → Vec d := fun ω => weightedMean P.p (fun k => gradient (P.F k) (R.w t k ω))
  let a : Ω → Vec d := fun ω => wbar P R t ω - P.optimum - R.eta t • gb ω
  have hw2 : MemLp (wbar P R t) 2 prob := by
    change MemLp (fun ω => ∑ k, P.p k • R.w t k ω) 2 prob
    exact memLp_finsetSum _ (fun k _ => (h.w_L2 t k).const_smul (P.p k))
  have hg2 : MemLp gb 2 prob := by
    apply memLp_finsetSum
    intro k hk
    exact (h.grad_L2 t k).const_smul (P.p k)
  have hn2 (k : Fin N) : MemLp (noise P R t k) 2 prob := (h.g_L2 t k).sub (h.grad_L2 t k)
  have hgn2 : MemLp (gnoise P R t) 2 prob := by
    change MemLp (fun ω => ∑ k, P.p k • noise P R t k ω) 2 prob
    apply memLp_finsetSum
    intro k hk
    exact (hn2 k).const_smul (P.p k)
  have ha2 : MemLp a 2 prob := (hw2.sub (memLp_const P.optimum)).sub (hg2.const_smul (R.eta t))
  have hgmeas (k : Fin N) : AEStronglyMeasurable[h.history t]
      (fun ω => gradient (P.F k) (R.w t k ω)) prob :=
    stronglyMeasurable_condExp.aestronglyMeasurable.congr (h.unbiased t k)
  have hwmeas : StronglyMeasurable[h.history t] (wbar P R t) := by
    change StronglyMeasurable[h.history t] (fun ω => ∑ k, P.p k • R.w t k ω)
    apply Finset.stronglyMeasurable_fun_sum
    intro k hk
    exact (h.adapted t k).const_smul (P.p k)
  have hgbmeas : AEStronglyMeasurable[h.history t] gb prob := by
    have hm : StronglyMeasurable[h.history t]
        (fun ω => ∑ k, P.p k • prob[R.g t k | h.history t] ω) :=
      Finset.stronglyMeasurable_fun_sum _ (fun k _ => stronglyMeasurable_condExp.const_smul (P.p k))
    apply hm.aestronglyMeasurable.congr
    filter_upwards [ae_all_iff.mpr (h.unbiased t)] with ω hw
    dsimp [gb, weightedMean]
    exact Finset.sum_congr rfl (fun k _ => congrArg (fun v => P.p k • v) (hw k))
  have hameas : AEStronglyMeasurable[h.history t] a prob :=
    (hwmeas.aestronglyMeasurable.sub aestronglyMeasurable_const).sub (hgbmeas.const_smul (R.eta t))
  have hcn (k : Fin N) : prob[noise P R t k | h.history t] =ᵐ[prob] 0 := by
    have hs := condExp_sub ((h.g_L2 t k).integrable (by norm_num))
      ((h.grad_L2 t k).integrable (by norm_num)) (h.history t)
    have he := condExp_of_aestronglyMeasurable' (h.history_le t) (hgmeas k)
      ((h.grad_L2 t k).integrable (by norm_num))
    filter_upwards [hs, h.unbiased t k, he] with ω hs hu he
    change prob[(R.g t k - fun ω => gradient (P.F k) (R.w t k ω)) | h.history t] ω = 0
    rw [hs]
    simp only [Pi.sub_apply, hu, he, sub_self]
  have hcross (k : Fin N) : (∫ ω, inner ℝ (a ω) (noise P R t k ω) ∂prob) = 0 :=
    conditional_inner_zero prob (h.history t) (h.history_le t) hameas ha2 (hn2 k) (hcn k)
  have hicross : Integrable (fun ω => inner ℝ (a ω) (gnoise P R t ω)) prob :=
    l2_inner_integrable prob ha2 hgn2
  have hcross_sum : (∫ ω, inner ℝ (a ω) (gnoise P R t ω) ∂prob) = 0 := by
    simp only [gnoise, weightedMean, inner_sum, inner_smul_right]
    rw [integral_finsetSum _ (fun k _ => (l2_inner_integrable prob ha2 (hn2 k)).const_mul _)]
    simp only [integral_const_mul, hcross, mul_zero, Finset.sum_const_zero]
  have hv (ω : Ω) : vbar P R t ω - P.optimum = a ω - R.eta t • gnoise P R t ω := by
    dsimp [vbar, vlocal, a, gb, gnoise, noise, wbar, weightedMean]
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, Finset.smul_sum]
    have hcomm : ∀ k : Fin N, P.p k * R.eta t = R.eta t * P.p k := fun k => mul_comm _ _
    simp only [hcomm]
    abel
  have hsq : (∫ ω, ‖vbar P R t ω-P.optimum‖^2 ∂prob) =
      (∫ ω, ‖a ω‖^2 ∂prob) + R.eta t^2 * ∫ ω, ‖gnoise P R t ω‖^2 ∂prob := by
    simp_rw [hv, norm_sub_sq_real, norm_smul, real_inner_smul_right,
      mul_pow, Real.norm_eq_abs, sq_abs]
    have he1 := integral_add
      ((ha2.integrable_norm_pow (by norm_num)).sub ((hicross.const_mul (R.eta t)).const_mul 2))
      ((hgn2.integrable_norm_pow (by norm_num)).const_mul (R.eta t^2))
    have he2 := integral_sub (ha2.integrable_norm_pow (by norm_num))
      ((hicross.const_mul (R.eta t)).const_mul 2)
    simp only [Pi.sub_apply] at he1 he2
    rw [he1, he2]
    simp only [integral_const_mul, hcross_sum, mul_zero, sub_zero]
  have hwd : Integrable (fun ω => ‖wbar P R t ω-P.optimum‖^2) prob :=
    (hw2.sub (memLp_const P.optimum)).integrable_norm_pow (by norm_num)
  have hd : Integrable (dispersion P R t) prob :=
    integrable_finsetSum _ (fun k _ => (((hw2.sub (h.w_L2 t k)).integrable_norm_pow (by norm_num)).const_mul _))
  have hpoint (ω : Ω) := deterministic_descent P (fun k => R.w t k ω) (R.eta t) heta hsmall
  have hib := integral_mono (ha2.integrable_norm_pow (by norm_num))
    (((hwd.const_mul _).add (integrable_const _)).add (hd.const_mul 2)) hpoint
  simp only [Pi.add_apply] at hib
  have he1 := integral_add ((hwd.const_mul (1-R.eta t*P.mu)).add
      (integrable_const (6*P.L*R.eta t^2*gap P))) (hd.const_mul 2)
  have he2 := integral_add (hwd.const_mul (1-R.eta t*P.mu))
      (integrable_const (6*P.L*R.eta t^2*gap P))
  simp only [Pi.add_apply] at he1 he2
  rw [he1, he2] at hib
  simp only [integral_const_mul] at hib
  have hone : prob.real Set.univ = 1 := by simp [Measure.real]
  simp only [integral_const, hone, one_smul] at hib
  rw [hsq]
  linarith

theorem problem_mu_le_L {d N} (P : Problem d N) (hd : 0 < d) (hN : 0 < N) :
    P.mu ≤ P.L := by
  let x : Vec d := WithLp.toLp 2 (fun _ => 1)
  have hx : x ≠ 0 := by
    intro h
    have hh := congrArg (fun v : Vec d => v ⟨0, hd⟩) h
    norm_num [x] at hh
  have hn : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hs := P.smooth ⟨0, hN⟩ 0 x
  have hc := P.convex ⟨0, hN⟩ 0 x
  simp only [sub_zero] at hs hc
  nlinarith

theorem global_objective_upper {d N} (P : Problem d N) (x : Vec d) :
    globalF P x - globalF P P.optimum ≤ P.L / 2 * ‖x-P.optimum‖^2 := by
  classical
  have hd : ∀ k, DifferentiableAt ℝ (fun y => P.p k * P.F k y) P.optimum :=
    fun k => (P.differentiable k P.optimum).const_mul _
  have hz : fderiv ℝ (globalF P) P.optimum = 0 :=
    (P.global_minimal.isLocalMin (by simp)).fderiv_eq_zero
  have hi : (∑ k, P.p k * inner ℝ (gradient (P.F k) P.optimum) (x-P.optimum)) = 0 := by
    change fderiv ℝ (fun y => ∑ k, P.p k * P.F k y) P.optimum = 0 at hz
    have he := congrArg (fun f : Vec d →L[ℝ] ℝ => f (x-P.optimum)) hz
    simp only [globalF, fderiv_fun_sum (fun k _ => hd k),
      fderiv_const_mul (P.differentiable _ P.optimum), ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul] at he
    simpa only [inner_gradient_left, ContinuousLinearMap.zero_apply] using he
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (P.smooth k P.optimum x) (P.p_nonneg k))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.p_sum, one_mul, hi] at hs
  change globalF P x ≤ globalF P P.optimum + 0 + _ at hs
  linarith

theorem full_mean_update {Ω d N K} [MeasurableSpace Ω] (prob : Measure Ω)
    (P : Problem d N) (R : FedProcess Ω d N K) (hr : RunLaw P R prob 0)
    (t : ℕ) (ht : 1 ≤ t) : wbar P R (t+1) =ᵐ[prob] vbar P R t := by
  classical
  filter_upwards [ae_all_iff.mpr (hr.update t ht)] with ω hw
  dsimp [wbar, weightedMean]
  by_cases hs : Sync R.E (t+1)
  · simp only [hs, ite_true] at hw
    simp only [hw, ← Finset.sum_smul, P.p_sum, one_smul]
  · simp only [hs, ite_false] at hw
    simp only [hw]
    rfl

theorem rate_schedule_properties {d N Ω K} (P : Problem d N) (R : FedProcess Ω d N K)
    (hd : 0 < d) (hN : 0 < N)
    (he : ∀ t, 1 ≤ t → R.eta t = 2 / (P.mu * (gamma P R.E + t))) :
    2 ≤ gamma P R.E ∧
    (∀ t, 1 ≤ t → 0 < R.eta t ∧ R.eta t ≤ 1 / (4 * P.L)) ∧
    (∀ s t, 1 ≤ s → s ≤ t → R.eta t ≤ R.eta s) ∧
    (∀ t, 1 ≤ t → R.eta t ≤ 2 * R.eta (t+R.E)) := by
  have hm := P.mu_pos
  have hL := P.L_pos
  have hml := problem_mu_le_L P hd hN
  have hg8 : 8 ≤ gamma P R.E := by
    have hh : 1 ≤ P.L / P.mu := (le_div_iff₀ hm).mpr (by linarith)
    exact (by linarith : 8 ≤ 8 * (P.L / P.mu)).trans (le_max_left _ _)
  have hgE : (R.E : ℝ) ≤ gamma P R.E := le_max_right _ _
  have hden (t : ℕ) : 0 < P.mu * (gamma P R.E + t) := by
    exact mul_pos hm (by have := Nat.cast_nonneg (α := ℝ) t; linarith)
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · intro t ht
    rw [he t ht]
    refine ⟨div_pos (by norm_num) (hden t), ?_⟩
    apply (div_le_div_iff₀ (hden t) (show 0 < 4 * P.L by positivity)).mpr
    have hh := le_max_left (8 * (P.L / P.mu)) (R.E : ℝ)
    change 8 * (P.L / P.mu) ≤ gamma P R.E at hh
    have hh' := mul_le_mul_of_nonneg_left hh hm.le
    have heq : P.mu * (8 * (P.L / P.mu)) = 8 * P.L := by field_simp
    rw [heq] at hh'
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  · intro s t hs hst
    rw [he s hs, he t (by omega)]
    apply div_le_div_of_nonneg_left (by norm_num) (hden s)
    exact mul_le_mul_of_nonneg_left (add_le_add_right (show (s : ℝ) ≤ (t : ℝ) by exact_mod_cast hst) _) hm.le
  · intro t ht
    rw [he t ht, he (t+R.E) (by omega)]
    have heq : 2 * (2 / (P.mu * (gamma P R.E + ↑(t + R.E)))) =
        4 / (P.mu * (gamma P R.E + ↑(t + R.E))) := by ring
    rw [heq]
    apply (div_le_div_iff₀ (hden t) (hden (t+R.E))).mpr
    push_cast
    nlinarith [mul_nonneg hm.le (show 0 ≤ gamma P R.E + t - R.E by
      have := Nat.cast_nonneg (α := ℝ) t; linarith)]

theorem finite_rate_bound (delta : ℕ → ℝ) (g b : ℝ) (T : ℕ)
    (hg : 2 ≤ g) (hb : 0 ≤ b) (hT : 1 ≤ T) (hd : ∀ t, 0 ≤ delta t)
    (hstep : ∀ t, 1 ≤ t → t < T →
      delta (t+1) ≤ (1-2/(g+t))*delta t + b/(g+t)^2) :
    delta T ≤ (b + g * delta 1) / (g+T-1) := by
  let dc : ℕ → ℝ := fun t => if t ≤ T then delta t else 0
  let v := max b (g * delta 1)
  have hv : 0 ≤ v := hb.trans (le_max_left _ _)
  have hrec : ∀ t, 1 ≤ t → dc (t+1) ≤ (1-2/(g+t))*dc t + b/(g+t)^2 := by
    intro t ht
    by_cases hlt : t < T
    · simpa only [dc, if_pos (by omega : t+1 ≤ T), if_pos (by omega : t ≤ T)] using hstep t ht hlt
    · have hcoef : 0 ≤ 1-2/(g+t) := by
        apply sub_nonneg.mpr
        apply (div_le_one (by have := Nat.cast_nonneg (α := ℝ) t; linarith)).mpr
        have := Nat.cast_nonneg (α := ℝ) t; linarith
      have hdc : 0 ≤ dc t := by dsimp [dc]; split_ifs <;> simp [hd]
      dsimp only [dc]
      rw [if_neg (by omega : ¬ t+1 ≤ T)]
      exact add_nonneg (mul_nonneg hcoef hdc) (div_nonneg hb (sq_nonneg _))
  have hh := rate_induction dc g v b hg hv (le_max_left _ _)
    (by simpa only [dc, if_pos hT] using le_max_right b (g*delta 1)) hrec (T-1)
  rw [Nat.sub_add_cancel hT] at hh
  simp only [dc, if_pos (le_refl T)] at hh
  have hden : g + (T : ℝ) - 1 = g + ((T-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hT, Nat.cast_one]; ring
  rw [← hden] at hh
  apply hh.trans
  apply div_le_div_of_nonneg_right _ (by have := Nat.cast_nonneg (α := ℝ) (T-1); linarith [hden])
  exact max_le (le_add_of_nonneg_right (mul_nonneg (by linarith) (hd 1)))
    (le_add_of_nonneg_left hb)

theorem prove_claim_1 : claim_1 := by
  intro Ω m prob hp d N K P R hd hN hK hbal hn hr sigma G T hT hsync he hnoise hgrad hobj
  classical
  dsimp only
  simp only [ite_true, add_zero]
  obtain ⟨hg, heta, hanti, hdouble⟩ := rate_schedule_properties P R hd hN he
  have hm := P.mu_pos
  have hL := P.L_pos
  let D : ℕ → ℝ := fun t => ∫ ω, ‖wbar P R t ω-P.optimum‖^2 ∂prob
  let B := budget P sigma R.E G
  have hw2 (t : ℕ) : MemLp (wbar P R t) 2 prob := by
    change MemLp (fun ω => ∑ k, P.p k • R.w t k ω) 2 prob
    exact memLp_finsetSum _ (fun k _ => (hn.w_L2 t k).const_smul (P.p k))
  have hd2 (t : ℕ) : Integrable (fun ω => ‖wbar P R t ω-P.optimum‖^2) prob :=
    ((hw2 t).sub (memLp_const P.optimum)).integrable_norm_pow (by norm_num)
  have hD (t : ℕ) : 0 ≤ D t := integral_nonneg (fun _ => sq_nonneg _)
  have hB : 0 ≤ B := by
    dsimp [B, budget]
    exact add_nonneg (add_nonneg (Finset.sum_nonneg (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (by positivity) (gap_nonneg P))) (by positivity)
  have hstep (t : ℕ) (ht : 1 ≤ t) (htT : t < T) :
      D (t+1) ≤ (1-2/(gamma P R.E+t))*D t +
        (4*B/P.mu^2)/(gamma P R.E+t)^2 := by
    have h5 := @prove_claim_5 Ω m prob hp d N K P R hn t (heta t ht).1 (heta t ht).2
    have h6 := @prove_claim_6 Ω m prob hp d N K P R hn t sigma (fun k => hnoise t k ht htT)
    have h7 := dispersion_bound_from_one prob P R hn 0 hr
      (fun s hs => (heta s hs).1.le) hanti hdouble G t ht
      (fun s k hs hst => hgrad s k hs (by omega))
    have heq : D (t+1) = ∫ ω, ‖vbar P R t ω-P.optimum‖^2 ∂prob :=
      integral_congr_ae ((full_mean_update prob P R hr t ht).fun_comp (fun v => ‖v-P.optimum‖^2))
    rw [heq]
    have hbnd := mul_le_mul_of_nonneg_left h6 (sq_nonneg (R.eta t))
    have hbnd2 := mul_le_mul_of_nonneg_left h7 (by norm_num : (0 : ℝ) ≤ 2)
    have hmain : (∫ ω, ‖vbar P R t ω-P.optimum‖^2 ∂prob) ≤
        (1-R.eta t*P.mu)*D t + R.eta t^2*B := by
      dsimp [B, budget, D] at *
      nlinarith [h5, hbnd, hbnd2]
    apply hmain.trans_eq
    rw [he t ht]
    have hden : gamma P R.E + (t : ℝ) ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) t; linarith
    field_simp
    <;> ring
  have hrate := finite_rate_bound D (gamma P R.E) (4*B/P.mu^2) T hg
    (by positivity) hT hD hstep
  have hterminal : (∫ ω, globalF P (wbar P R T ω) ∂prob)-globalF P P.optimum ≤ P.L/2*D T := by
    have hi := integral_mono (hobj.sub (integrable_const (globalF P P.optimum)))
      ((hd2 T).const_mul (P.L/2)) (fun ω => global_objective_upper P (wbar P R T ω))
    simp only [Pi.sub_apply] at hi
    rw [integral_sub hobj (integrable_const _), integral_const_mul] at hi
    simpa using hi
  apply hterminal.trans
  apply (mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ P.L/2)).trans_eq
  dsimp [B, D]
  have hden : gamma P R.E + (T : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  field_simp
  <;> ring

theorem product_two_marginals {N K : ℕ} (p : Fin N → ℝ) (hp : ∑ k, p k = 1)
    (i j : Fin K) (hij : i ≠ j) (f g : Fin N → ℝ) :
    (∑ s : Fin K → Fin N, (∏ l, p (s l)) * (f (s i) * g (s j))) =
      (∑ k, p k * f k) * (∑ k, p k * g k) := by
  classical
  have hh (s : Fin K → Fin N) :
      (∏ l, p (s l) * ((if l = i then f (s l) else 1) * (if l = j then g (s l) else 1))) =
      (∏ l, p (s l)) * (f (s i) * g (s j)) := by
    simp only [Finset.prod_mul_distrib]
    simp
  simp_rw [← hh]
  have h := Finset.prod_univ_sum (fun _ : Fin K => (Finset.univ : Finset (Fin N)))
    (fun l k => p k * ((if l = i then f k else 1) * (if l = j then g k else 1)))
  simp only [Fintype.piFinset_univ] at h
  rw [← h]
  have he (l : Fin K) : (∑ k, p k * ((if l = i then f k else 1) * (if l = j then g k else 1))) =
      (if l = i then ∑ k, p k * f k else 1) * (if l = j then ∑ k, p k * g k else 1) := by
    by_cases hi : l = i <;> by_cases hj : l = j <;> simp_all
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp

theorem product_inner_marginals {d N K : ℕ} (p : Fin N → ℝ) (hp : ∑ k, p k = 1)
    (i j : Fin K) (hij : i ≠ j) (v : Fin N → Vec d) :
    (∑ s : Fin K → Fin N, (∏ l, p (s l)) * inner ℝ (v (s i)) (v (s j))) =
      inner ℝ (weightedMean p v) (weightedMean p v) := by
  classical
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (a : Fin d) := product_two_marginals p hp j i (Ne.symm hij) (fun k => v k a) (fun k => v k a)
  simp_rw [h]
  simp only [weightedMean, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem samplingI_variance {d N K : ℕ} (p : Fin N → ℝ) (hp : ∑ k, p k = 1)
    (hK : 0 < K) (v : Fin N → Vec d) :
    expectI p (fun s : Fin K → Fin N => ‖sampleI v s-weightedMean p v‖^2) =
      (1/(K : ℝ)) * ∑ k, p k * ‖v k-weightedMean p v‖^2 := by
  classical
  let a : Fin N → Vec d := fun k => v k - weightedMean p v
  have ha : weightedMean p a = 0 := by
    dsimp [a, weightedMean]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp, one_smul, sub_self]
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hK
  have hs (s : Fin K → Fin N) : sampleI v s - weightedMean p v = (1/(K : ℝ)) • ∑ j, a (s j) := by
    dsimp [sampleI, a]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      smul_sub, smul_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp [hK0]
  have hc (i j : Fin K) : (∑ s : Fin K → Fin N,
      (∏ l, p (s l)) * inner ℝ (a (s i)) (a (s j))) =
      if i = j then ∑ k, p k * ‖a k‖^2 else 0 := by
    split_ifs with hij
    · subst j
      simp only [real_inner_self_eq_norm_sq]
      exact product_marginal p hp i (fun k => ‖a k‖^2)
    · rw [product_inner_marginals p hp i j hij, ha, inner_zero_left]
  simp only [expectI, hs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  have hsq (s : Fin K → Fin N) : ‖∑ j, a (s j)‖^2 =
      ∑ i, ∑ j, inner ℝ (a (s i)) (a (s j)) := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
    exact Finset.sum_comm
  simp_rw [hsq]
  calc
    _ = (1/(K : ℝ))^2 * ∑ i : Fin K, ∑ j : Fin K,
        ∑ s : Fin K → Fin N, (∏ l, p (s l)) * inner ℝ (a (s i)) (a (s j)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro s hss
      ring
    _ = _ := by
      simp only [hc]
      simp [a]
      field_simp
      <;> ring

theorem subset_pair_incidence {N K : ℕ} (hK : 2 ≤ K) (i j : Fin N) (hij : i ≠ j) :
    (((Finset.univ : Finset (Fin N)).powersetCard K).filter (fun s => i ∈ s ∧ j ∈ s)).card =
      (N-2).choose (K-2) := by
  classical
  have hh := Finset.card_filter_powersetCard_subset ({i,j} : Finset (Fin N)) Finset.univ K
    (Finset.subset_univ _) (by simpa [hij] using hK)
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.card_pair hij,
    Finset.card_univ, Fintype.card_fin] using hh

theorem subset_centered_second_moment {d N K : ℕ} (hK : 2 ≤ K)
    (a : Fin N → Vec d) (ha : ∑ i, a i = 0) :
    (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard K, ‖∑ i ∈ s, a i‖^2) =
      (((N-1).choose (K-1) : ℝ) - ((N-2).choose (K-2) : ℝ)) * ∑ i, ‖a i‖^2 := by
  classical
  let S := (Finset.univ : Finset (Fin N)).powersetCard K
  have hc (i j : Fin N) : (∑ s ∈ S, if i ∈ s ∧ j ∈ s then inner ℝ (a i) (a j) else 0) =
      (if i = j then ((N-1).choose (K-1) : ℝ) else ((N-2).choose (K-2) : ℝ)) * inner ℝ (a i) (a j) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    split_ifs with hij
    · subst j
      simp only [and_self]
      have hh := Finset.card_filter_powersetCard_subset ({i} : Finset (Fin N)) Finset.univ K
        (Finset.subset_univ _) (by simpa using (show 1 ≤ K by omega))
      simpa [S] using congrArg (fun n : ℕ => (n : ℝ)) hh
    · exact_mod_cast subset_pair_incidence hK i j hij
  have hoff (i : Fin N) : (∑ j, if i = j then (0 : ℝ) else inner ℝ (a i) (a j)) = -‖a i‖^2 := by
    have hh : (∑ j, inner ℝ (a i) (a j)) = 0 := by rw [← inner_sum, ha, inner_zero_right]
    have he : (∑ j, inner ℝ (a i) (a j)) = ‖a i‖^2 +
        ∑ j, if i = j then 0 else inner ℝ (a i) (a j) := by
      rw [← real_inner_self_eq_norm_sq]
      have hh : (∑ j : Fin N, if i = j then inner ℝ (a i) (a j) else 0) = inner ℝ (a i) (a i) := by simp
      rw [← hh]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hij : i = j <;> simp [hij]
    linarith
  have hexp (s : Finset (Fin N)) : ‖∑ i ∈ s, a i‖^2 =
      ∑ i : Fin N, ∑ j : Fin N, if i ∈ s ∧ j ∈ s then inner ℝ (a i) (a j) else 0 := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
    rw [Finset.sum_comm]
    simp only [ite_and]
    simp
  simp_rw [hexp]
  calc
    _ = ∑ i : Fin N, ∑ j : Fin N, ∑ s ∈ S,
        if i ∈ s ∧ j ∈ s then inner ℝ (a i) (a j) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = _ := by
      simp_rw [hc]
      have he (i j : Fin N) :
          (if i = j then ((N-1).choose (K-1) : ℝ) else ((N-2).choose (K-2) : ℝ)) * inner ℝ (a i) (a j) =
          (if i = j then ((N-1).choose (K-1) : ℝ) * ‖a i‖^2 else 0) +
            ((N-2).choose (K-2) : ℝ) * (if i = j then 0 else inner ℝ (a i) (a j)) := by
        split_ifs with hij <;> simp [hij]
      simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, hoff]
      simp [← Finset.mul_sum]
      ring

theorem samplingII_variance {d N K : ℕ} (hN : 1 < N) (hK : 0 < K) (hKN : K < N)
    (v : Fin N → Vec d) :
    expectII K (fun s => ‖sampleII K v s - weightedMean (fun _ => 1/(N : ℝ)) v‖^2) =
      (((N : ℝ)-K)/((N : ℝ)-1)) * (1/(K : ℝ)) *
        ((1/(N : ℝ)) * ∑ k, ‖v k-weightedMean (fun _ => 1/(N : ℝ)) v‖^2) := by
  classical
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hn1 : (N : ℝ)-1 ≠ 0 := by
    have : (1 : ℝ) < N := by exact_mod_cast hN
    linarith
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hK
  have hc : (N.choose K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hKN.le))
  let z := weightedMean (fun _ : Fin N => 1/(N : ℝ)) v
  let a := fun k => v k-z
  have ha : ∑ i, a i = 0 := by
    dsimp [a, z, weightedMean]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp [hn]
  have hs (s : Finset (Fin N)) (hsc : s.card = K) :
      sampleII K v s-z = (1/(K : ℝ)) • ∑ i ∈ s, a i := by
    dsimp [sampleII, a]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, hsc,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul]
    simp [hk]
  change expectII K (fun s => ‖sampleII K v s-z‖^2) = _
  unfold expectII
  simp only [smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have he : (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard K, ‖sampleII K v s-z‖^2) =
      (1/(K : ℝ))^2 * ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard K, ‖∑ i ∈ s, a i‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hss
    rw [hs s (Finset.mem_powersetCard.mp hss).2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [he]
  by_cases hK1 : K = 1
  · subst K
    simp only [Nat.choose_one_right, Nat.cast_one, one_div, inv_one, one_pow, one_mul,
      Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk, Finset.sum_singleton]
    dsimp [a, z]
    field_simp
  · rw [subset_centered_second_moment (by omega) a ha]
    have hm1 : (N : ℝ) * ((N-1).choose (K-1) : ℝ) = (N.choose K : ℝ) * K := by
      have hh := Nat.add_one_mul_choose_eq (N-1) (K-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel (by omega : 1 ≤ K)] at hh
      exact_mod_cast hh
    have hm2 : ((N : ℝ)-1) * ((N-2).choose (K-2) : ℝ) =
        ((N-1).choose (K-1) : ℝ) * ((K : ℝ)-1) := by
      have hh := Nat.add_one_mul_choose_eq (N-2) (K-2)
      have hn' : N-2+1 = N-1 := by omega
      have hk' : K-2+1 = K-1 := by omega
      rw [hn', hk'] at hh
      have hh' : ((N-1 : ℕ) : ℝ) * ((N-2).choose (K-2) : ℝ) =
          ((N-1).choose (K-1) : ℝ) * ((K-1 : ℕ) : ℝ) := by exact_mod_cast hh
      simpa only [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] using hh'
    have halg : (1/(N.choose K : ℝ)) * ((1/(K : ℝ))^2 *
        (((N-1).choose (K-1) : ℝ)-((N-2).choose (K-2) : ℝ))) =
        (((N : ℝ)-K)/((N : ℝ)-1))*(1/(K : ℝ))*(1/(N : ℝ)) := by
      field_simp
      nlinarith [congrArg (fun x : ℝ => x * ((N : ℝ)-K)) hm1,
        congrArg (fun x : ℝ => x * (N : ℝ)) hm2]
    dsimp [a, z] at *
    calc
      _ = ((1/(N.choose K : ℝ)) * ((1/(K : ℝ))^2 *
          (((N-1).choose (K-1) : ℝ)-((N-2).choose (K-2) : ℝ)))) *
          ∑ i, ‖v i-weightedMean (fun _ => 1/(N : ℝ)) v‖^2 := by ring
      _ = _ := by rw [halg]; ring

theorem updated_dispersion_bound_from_one {Ω d N K} [MeasurableSpace Ω] (prob : Measure Ω)
    [IsProbabilityMeasure prob] (P : Problem d N) (R : FedProcess Ω d N K)
    (hn : NoiseLaw P R prob) (scheme : ℕ) (hr : RunLaw P R prob scheme)
    (he_nonneg : ∀ t, 1 ≤ t → 0 ≤ R.eta t)
    (he_anti : ∀ s t, 1 ≤ s → s ≤ t → R.eta t ≤ R.eta s)
    (he_double : ∀ t, 1 ≤ t → R.eta t ≤ 2 * R.eta (t + R.E))
    (G : ℝ) (t : ℕ) (ht : 1 ≤ t)
    (hb : ∀ s k, 1 ≤ s → s ≤ t → (∫ ω, ‖R.g s k ω‖^2 ∂prob) ≤ G^2) :
    (∫ ω, ∑ k, P.p k * ‖vbar P R t ω-vlocal R t ω k‖^2 ∂prob) ≤ 4 * R.eta t ^ 2 * (R.E : ℝ)^2 * G^2 := by
  classical
  let a := if t < R.E then 1 else (t / R.E) * R.E
  obtain ⟨ha, hat, hlen, hend, hsync, hnosync⟩ := last_sync_arithmetic R.E t R.E_pos ht
  change 1 ≤ a at ha
  change a ≤ t at hat
  change t - a ≤ R.E - 1 at hlen
  change t ≤ a + R.E at hend
  change a = 1 ∨ Sync R.E a at hsync
  change ∀ s, a ≤ s → s < t → ¬ Sync R.E (s+1) at hnosync
  have heta (s : ℕ) (hs : s ∈ Finset.Ico a (t+1)) : R.eta s ≤ 2 * R.eta t := by
    have hs' := Finset.mem_Ico.mp hs
    exact (he_anti a s ha hs'.1).trans ((he_double a ha).trans (mul_le_mul_of_nonneg_left (he_anti t (a + R.E) ht hend) (by norm_num)))
  have hv2 (k : Fin N) : MemLp (fun ω => vlocal R t ω k) 2 prob :=
    (hn.w_L2 t k).sub ((hn.g_L2 t k).const_smul (R.eta t))
  have hmean : MemLp (vbar P R t) 2 prob := by
    change MemLp (fun ω => ∑ k, P.p k • vlocal R t ω k) 2 prob
    exact memLp_finsetSum _ (fun k _ => (hv2 k).const_smul (P.p k))
  have hdisp : Integrable (fun ω => ∑ k, P.p k * ‖vbar P R t ω-vlocal R t ω k‖^2) prob := by
    exact integrable_finsetSum _ (fun k _ => ((hmean.sub (hv2 k)).integrable_norm_pow (by norm_num)).const_mul _)
  have hN : 0 < N := by
    by_contra h
    have hz : N = 0 := by omega
    have hh := P.p_sum
    subst N
    simp at hh
  let k0 : Fin N := ⟨0, hN⟩
  have hw := synchronized_models prob P R scheme hr a ha hsync
  have htraj (k : Fin N) : (fun ω => vlocal R t ω k-R.w a k ω) =ᵐ[prob]
      (fun ω => -(∑ s ∈ Finset.Ico a (t+1), R.eta s • R.g s k ω)) := by
    filter_upwards [local_trajectory prob P R scheme hr a t ha hat hnosync k] with ω hw
    rw [Finset.sum_Ico_succ_top hat]
    dsimp [vlocal]
    rw [neg_add]
    calc
      _ = (R.w t k ω-R.w a k ω)-R.eta t • R.g t k ω := by abel
      _ = _ := by rw [hw]; abel
  have hae : ∀ᵐ ω ∂prob, ∀ k, R.w a k ω = R.w a k0 ω ∧
      vlocal R t ω k - R.w a k ω = -(∑ s ∈ Finset.Ico a (t+1), R.eta s • R.g s k ω) := by
    exact ae_all_iff.mpr (fun k => (hw k k0).and (htraj k))
  have hpoint : ∀ᵐ ω ∂prob, (∑ k, P.p k * ‖vbar P R t ω-vlocal R t ω k‖^2) ≤
      ∑ k, P.p k * ((t+1-a : ℕ) : ℝ) * ∑ s ∈ Finset.Ico a (t+1), (2 * R.eta t)^2 * ‖R.g s k ω‖^2 := by
    filter_upwards [hae] with ω hw
    have hv := weighted_variance_identity P.p P.p_sum (vlocal R t ω) (R.w a k0 ω)
    calc
      (∑ k, P.p k * ‖vbar P R t ω-vlocal R t ω k‖^2) ≤ ∑ k, P.p k * ‖vlocal R t ω k - R.w a k0 ω‖^2 := by
        change (∑ k, P.p k * ‖weightedMean P.p (vlocal R t ω) - vlocal R t ω k‖^2) ≤ _
        rw [hv]
        exact sub_le_self _ (sq_nonneg _)
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [← (hw k).1, (hw k).2, norm_neg]
        have hs := norm_sum_sq_bound (Finset.Ico a (t+1)) (fun s => R.eta s • R.g s k ω)
        rw [Nat.card_Ico] at hs
        calc
          _ ≤ P.p k * (((t+1-a : ℕ) : ℝ) * ∑ s ∈ Finset.Ico a (t+1), ‖R.eta s • R.g s k ω‖^2) :=
            mul_le_mul_of_nonneg_left hs (P.p_nonneg k)
          _ ≤ _ := by
            simp only [← mul_assoc]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (P.p_nonneg k) (Nat.cast_nonneg _))
            apply Finset.sum_le_sum
            intro s hs
            rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (he_nonneg s (by have := (Finset.mem_Ico.mp hs).1; omega)) (heta s hs) 2) (sq_nonneg _)
  have hgi (s : ℕ) (k : Fin N) : Integrable (fun ω => ‖R.g s k ω‖^2) prob :=
    (hn.g_L2 s k).integrable_norm_pow (by norm_num)
  have hri : Integrable (fun ω => ∑ k, P.p k * ((t+1-a : ℕ) : ℝ) *
      ∑ s ∈ Finset.Ico a (t+1), (2 * R.eta t)^2 * ‖R.g s k ω‖^2) prob := by
    exact integrable_finsetSum _ (fun k _ =>
      (integrable_finsetSum _ (fun s _ => (hgi s k).const_mul _)).const_mul _)
  have hi := integral_mono_ae hdisp hri hpoint
  have hcalc : (∫ ω, (∑ k, P.p k * ((t+1-a : ℕ) : ℝ) *
      ∑ s ∈ Finset.Ico a (t+1), (2 * R.eta t)^2 * ‖R.g s k ω‖^2) ∂prob) ≤
      4 * R.eta t ^ 2 * (((t+1-a : ℕ) : ℝ))^2 * G^2 := by
    rw [integral_finsetSum _ (fun k _ =>
      (integrable_finsetSum _ (fun s _ => (hgi s k).const_mul _)).const_mul _)]
    simp_rw [integral_const_mul, integral_finsetSum _ (fun s _ => (hgi s _).const_mul _), integral_const_mul]
    calc
      _ ≤ ∑ k, P.p k * ((t+1-a : ℕ) : ℝ) * ∑ s ∈ Finset.Ico a (t+1), (2 * R.eta t)^2 * G^2 := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (P.p_nonneg _) (Nat.cast_nonneg _))
        apply Finset.sum_le_sum
        intro s hs
        have hs' := Finset.mem_Ico.mp hs
        exact mul_le_mul_of_nonneg_left (hb s k (by omega) (by omega)) (sq_nonneg _)
      _ = _ := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        rw [← Finset.sum_mul, ← Finset.sum_mul, P.p_sum]
        ring
  have hcast : (((t+1-a : ℕ) : ℝ)) ≤ (R.E : ℝ) := by
    exact_mod_cast (show t+1-a ≤ R.E by have := R.E_pos; omega)
  exact hi.trans (hcalc.trans (by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg G)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 2) (by positivity)))

theorem independent_finite_integral {Ω A B : Type*} [MeasurableSpace Ω]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] (prob : Measure Ω) [IsProbabilityMeasure prob]
    (X : Ω → A) (Y : Ω → B) (hX : AEMeasurable X prob) (hY : AEMeasurable Y prob)
    (hi : IndepFun X Y prob) (q : A → ℝ) (hq : ∀ a, 0 ≤ q a)
    (hlaw : Measure.map X prob = ∑ a, ENNReal.ofReal (q a) • Measure.dirac a)
    (F : A × B → ℝ) (hF : Measurable F)
    (hFi : ∀ a, Integrable (fun ω => F (a,Y ω)) prob) :
    (∫ ω, F (X ω,Y ω) ∂prob) = ∑ a, q a * ∫ ω, F (a,Y ω) ∂prob := by
  classical
  have hxy := hX.prodMk hY
  have hm := (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hi
  have hactual : Integrable (fun ω => F (X ω,Y ω)) prob := by
    apply (integrable_finsetSum Finset.univ (fun a _ => (hFi a).norm)).mono'
      (hF.comp_aemeasurable hxy).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => Finset.single_le_sum
      (fun a _ => norm_nonneg (F (a,Y ω))) (Finset.mem_univ (X ω)))
  have hprod : Integrable F ((Measure.map X prob).prod (Measure.map Y prob)) := by
    rw [← hm]
    exact (integrable_map_measure hF.aestronglyMeasurable hxy).mpr hactual
  rw [← integral_map hxy hF.aestronglyMeasurable, hm, integral_prod F hprod]
  rw [hlaw]
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq _), smul_eq_mul]
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    exact integral_map hY (show AEStronglyMeasurable (fun y => F (a,y)) (Measure.map Y prob) from
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  · intro a ha
    exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)

theorem finite_weighted_variance_identity {d : ℕ} {A : Type*} [Fintype A] (p : A → ℝ)
    (hp : ∑ k, p k = 1) (x : A → Vec d) (z : Vec d) :
    (∑ k, p k * ‖(∑ k, p k • x k) - x k‖^2) =
      (∑ k, p k * ‖x k - z‖^2) - ‖(∑ k, p k • x k) - z‖^2 := by
  have hm : ∑ k, p k * inner ℝ ((∑ k, p k • x k)) (x k) =
      ‖(∑ k, p k • x k)‖^2 := by
    simp only [← inner_smul_right, ← inner_sum]
    exact real_inner_self_eq_norm_sq ((∑ k, p k • x k))
  have hz : ∑ k, p k * inner ℝ (x k) z = inner ℝ ((∑ k, p k • x k)) z := by
    simp only [← real_inner_smul_left, ← sum_inner]
  have hm' : ∑ k, p k * (2 * inner ℝ ((∑ k, p k • x k)) (x k)) = 2 * ‖(∑ k, p k • x k)‖^2 := by
    rw [← hm, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  have hz' : ∑ k, p k * (2 * inner ℝ (x k) z) = 2 * inner ℝ ((∑ k, p k • x k)) z := by
    rw [← hz, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  simp only [norm_sub_sq_real, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul, hm', hz']
  ring

theorem samplingI_second_moment {d N K : ℕ} (p : Fin N → ℝ) (hp : ∑ k, p k = 1)
    (hK : 0 < K) (v : Fin N → Vec d) (z : Vec d) :
    expectI p (fun s : Fin K → Fin N => ‖sampleI v s-z‖^2) =
      ‖weightedMean p v-z‖^2 + (1/(K : ℝ))*∑ k, p k * ‖v k-weightedMean p v‖^2 := by
  classical
  have hq : (∑ s : Fin K → Fin N, ∏ j, p (s j)) = 1 := by
    have hh := Finset.prod_univ_sum (fun _ : Fin K => (Finset.univ : Finset (Fin N))) (fun _ k => p k)
    simpa [hp] using hh.symm
  have hh := finite_weighted_variance_identity (fun s : Fin K → Fin N => ∏ j, p (s j)) hq
    (fun s => sampleI v s) z
  have hmu := samplingI_unbiased p hp hK v
  change (∑ s : Fin K → Fin N, (∏ j, p (s j)) • sampleI v s) = weightedMean p v at hmu
  rw [hmu] at hh
  simp_rw [norm_sub_rev (weightedMean p v)] at hh
  rw [norm_sub_rev z] at hh
  have hv := samplingI_variance p hp hK v
  dsimp only [expectI, smul_eq_mul] at hv ⊢
  linarith

theorem aggregationI_second_moment {Ω d N K} [MeasurableSpace Ω] (prob : Measure Ω)
    [IsProbabilityMeasure prob] (P : Problem d N) (R : FedProcess Ω d N K)
    (hn : NoiseLaw P R prob) (hr : RunLaw P R prob 1) (hK : 0 < K)
    (t : ℕ) (ht : 1 ≤ t) (hs : Sync R.E (t+1)) :
    (∫ ω, ‖wbar P R (t+1) ω-P.optimum‖^2 ∂prob) =
      (∫ ω, ‖vbar P R t ω-P.optimum‖^2 ∂prob) + (1/(K : ℝ))*
        ∫ ω, ∑ k, P.p k * ‖vlocal R t ω k-vbar P R t ω‖^2 ∂prob := by
  classical
  let Y : Ω → (Fin N → Vec d) := fun ω k => vlocal R t ω k
  have hv2 (k : Fin N) : MemLp (fun ω => Y ω k) 2 prob :=
    (hn.w_L2 t k).sub ((hn.g_L2 t k).const_smul (R.eta t))
  have hy : AEMeasurable Y prob := aemeasurable_pi_lambda (fun k => (hv2 k).aestronglyMeasurable.aemeasurable)
  have hf : Measurable (fun z : (Fin K → Fin N) × (Fin N → Vec d) => ‖sampleI z.2 z.1-P.optimum‖^2) := by
    apply Continuous.measurable
    apply continuous_prod_of_discrete_left.mpr
    intro s
    dsimp [sampleI]
    fun_prop
  have hfi (s : Fin K → Fin N) : Integrable (fun ω => ‖sampleI (Y ω) s-P.optimum‖^2) prob := by
    have hh : MemLp (fun ω => sampleI (Y ω) s) 2 prob :=
      (memLp_finsetSum Finset.univ (fun j _ => hv2 (s j))).const_smul (1/(K : ℝ))
    exact (hh.sub (memLp_const P.optimum)).integrable_norm_pow (by norm_num)
  have hmix := independent_finite_integral prob (R.indices (t+1)) Y
    (hr.index_measurable _).aemeasurable hy (hr.index_independent t)
    (fun s => ∏ j, P.p (s j)) (fun s => Finset.prod_nonneg (fun j _ => P.p_nonneg _))
    (hr.index_law rfl _) _ hf hfi
  have heq : wbar P R (t+1) =ᵐ[prob] fun ω => sampleI (Y ω) (R.indices (t+1) ω) := by
    filter_upwards [ae_all_iff.mpr (hr.update t ht)] with ω hw
    dsimp [wbar, weightedMean]
    simp only [hs, ite_true, Nat.one_ne_zero, ite_false] at hw
    simp only [hw, ← Finset.sum_smul, P.p_sum, one_smul]
    rfl
  have heqi : (∫ ω, ‖wbar P R (t+1) ω-P.optimum‖^2 ∂prob) =
      ∫ ω, ‖sampleI (Y ω) (R.indices (t+1) ω)-P.optimum‖^2 ∂prob :=
    integral_congr_ae (heq.fun_comp (fun v => ‖v-P.optimum‖^2))
  rw [heqi, hmix]
  simp only [Prod.fst, Prod.snd]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun s _ => (hfi s).const_mul (∏ j, P.p (s j)))]
  have hvbar2 : MemLp (vbar P R t) 2 prob := by
    change MemLp (fun ω => ∑ k, P.p k • Y ω k) 2 prob
    exact memLp_finsetSum _ (fun k _ => (hv2 k).const_smul (P.p k))
  have hi : Integrable (fun ω => ∑ k, P.p k * ‖Y ω k-vbar P R t ω‖^2) prob :=
    integrable_finsetSum _ (fun k _ => (((hv2 k).sub hvbar2).integrable_norm_pow (by norm_num)).const_mul _)
  have hpoint (ω : Ω) := samplingI_second_moment P.p P.p_sum hK (Y ω) P.optimum
  change (∫ ω, expectI P.p (fun s : Fin K → Fin N => ‖sampleI (Y ω) s-P.optimum‖^2) ∂prob) = _
  simp_rw [hpoint]
  exact integral_add ((hvbar2.sub (memLp_const P.optimum)).integrable_norm_pow (by norm_num)) (hi.const_mul (1/(K : ℝ)))


theorem rate_with_aggregation {Ω : Type} [MeasurableSpace Ω] (prob : Measure Ω)
    [IsProbabilityMeasure prob] {d N K} (P : Problem d N) (R : FedProcess Ω d N K)
    (hd : 0 < d) (hN : 0 < N) (scheme : ℕ) (hn : NoiseLaw P R prob) (hr : RunLaw P R prob scheme)
    (sigma : Fin N → ℝ) (G : ℝ) (T : ℕ) (hT : 1 ≤ T)
    (he : ∀ t, 1 ≤ t → R.eta t = 2/(P.mu*(gamma P R.E+t)))
    (hnoise : ∀ t k, 1 ≤ t → t < T → (∫ ω, ‖noise P R t k ω‖^2 ∂prob) ≤ sigma k^2)
    (hgrad : ∀ t k, 1 ≤ t → t < T → (∫ ω, ‖R.g t k ω‖^2 ∂prob) ≤ G^2)
    (hobj : Integrable (fun ω => globalF P (wbar P R T ω)) prob)
    (C : ℝ) (hC : 0 ≤ C)
    (hagg : ∀ t, 1 ≤ t → t < T →
      (∫ ω, ‖wbar P R (t+1) ω-P.optimum‖^2 ∂prob) ≤
      (∫ ω, ‖vbar P R t ω-P.optimum‖^2 ∂prob) + R.eta t^2*C) :
    (∫ ω, globalF P (wbar P R T ω) ∂prob)-globalF P P.optimum ≤
      (P.L/P.mu/(gamma P R.E+T-1))*(2*(budget P sigma R.E G+C)/P.mu+
        (P.mu*gamma P R.E/2)*(∫ ω, ‖wbar P R 1 ω-P.optimum‖^2 ∂prob)) := by
  classical
  let m := ‹MeasurableSpace Ω›
  let hp := ‹IsProbabilityMeasure prob›
  obtain ⟨hg, heta, hanti, hdouble⟩ := rate_schedule_properties P R hd hN he
  have hm := P.mu_pos
  have hL := P.L_pos
  let D : ℕ → ℝ := fun t => ∫ ω, ‖wbar P R t ω-P.optimum‖^2 ∂prob
  let B := budget P sigma R.E G + C
  have hw2 (t : ℕ) : MemLp (wbar P R t) 2 prob := by
    change MemLp (fun ω => ∑ k, P.p k • R.w t k ω) 2 prob
    exact memLp_finsetSum _ (fun k _ => (hn.w_L2 t k).const_smul (P.p k))
  have hd2 (t : ℕ) : Integrable (fun ω => ‖wbar P R t ω-P.optimum‖^2) prob :=
    ((hw2 t).sub (memLp_const P.optimum)).integrable_norm_pow (by norm_num)
  have hD (t : ℕ) : 0 ≤ D t := integral_nonneg (fun _ => sq_nonneg _)
  have hB : 0 ≤ B := by
    dsimp [B, budget]
    apply add_nonneg _ hC
    exact add_nonneg (add_nonneg (Finset.sum_nonneg (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (by positivity) (gap_nonneg P))) (by positivity)
  have hstep (t : ℕ) (ht : 1 ≤ t) (htT : t < T) :
      D (t+1) ≤ (1-2/(gamma P R.E+t))*D t +
        (4*B/P.mu^2)/(gamma P R.E+t)^2 := by
    have h5 := @prove_claim_5 Ω m prob hp d N K P R hn t (heta t ht).1 (heta t ht).2
    have h6 := @prove_claim_6 Ω m prob hp d N K P R hn t sigma (fun k => hnoise t k ht htT)
    have h7 := dispersion_bound_from_one prob P R hn scheme hr
      (fun s hs => (heta s hs).1.le) hanti hdouble G t ht
      (fun s k hs hst => hgrad s k hs (by omega))
    have heq := hagg t ht htT
    have hbnd := mul_le_mul_of_nonneg_left h6 (sq_nonneg (R.eta t))
    have hbnd2 := mul_le_mul_of_nonneg_left h7 (by norm_num : (0 : ℝ) ≤ 2)
    have hmain : (∫ ω, ‖vbar P R t ω-P.optimum‖^2 ∂prob) ≤
        (1-R.eta t*P.mu)*D t + R.eta t^2*(budget P sigma R.E G) := by
      dsimp [budget, D] at h5 ⊢
      nlinarith [h5, hbnd, hbnd2]
    have hmain' : D (t+1) ≤ (1-R.eta t*P.mu)*D t + R.eta t^2*B := by
      dsimp [D, B] at *
      nlinarith [hmain, heq]
    apply hmain'.trans_eq
    rw [he t ht]
    have hden : gamma P R.E + (t : ℝ) ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) t; linarith
    field_simp
    <;> ring
  have hrate := finite_rate_bound D (gamma P R.E) (4*B/P.mu^2) T hg
    (by positivity) hT hD hstep
  have hterminal : (∫ ω, globalF P (wbar P R T ω) ∂prob)-globalF P P.optimum ≤ P.L/2*D T := by
    have hi := integral_mono (hobj.sub (integrable_const (globalF P P.optimum)))
      ((hd2 T).const_mul (P.L/2)) (fun ω => global_objective_upper P (wbar P R T ω))
    simp only [Pi.sub_apply] at hi
    rw [integral_sub hobj (integrable_const _), integral_const_mul] at hi
    simpa using hi
  apply hterminal.trans
  apply (mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ P.L/2)).trans_eq
  dsimp [B, D]
  have hden : gamma P R.E + (T : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  field_simp
  <;> ring

theorem nonsync_mean_update {Ω d N K} [MeasurableSpace Ω] (prob : Measure Ω)
    (P : Problem d N) (R : FedProcess Ω d N K) (scheme : ℕ) (hr : RunLaw P R prob scheme)
    (t : ℕ) (ht : 1 ≤ t) (hs : ¬ Sync R.E (t+1)) : wbar P R (t+1) =ᵐ[prob] vbar P R t := by
  filter_upwards [ae_all_iff.mpr (hr.update t ht)] with ω hw
  dsimp [wbar, weightedMean]
  simp only [hs, ite_false] at hw
  simp only [hw]
  rfl

theorem prove_claim_2 : claim_2 := by
  intro Ω m prob hp d N K P R hd hN hK hbal hn hr sigma G T hT hsync he hnoise hgrad hobj
  classical
  dsimp only
  simp only [Nat.one_ne_zero, ite_false, ite_true]
  apply rate_with_aggregation prob P R hd hN 1 hn hr sigma G T hT he hnoise hgrad hobj
    ((4/(K : ℝ))*(R.E : ℝ)^2*G^2) (by positivity)
  intro t ht htT
  by_cases hs : Sync R.E (t+1)
  · rw [aggregationI_second_moment prob P R hn hr hK t ht hs]
    obtain ⟨hg, heta, hanti, hdouble⟩ := rate_schedule_properties P R hd hN he
    have hb := updated_dispersion_bound_from_one prob P R hn 1 hr
      (fun s hs => (heta s hs).1.le) hanti hdouble G t ht
      (fun s k hs hst => hgrad s k hs (by omega))
    have heq : (∫ ω, ∑ k, P.p k * ‖vlocal R t ω k-vbar P R t ω‖^2 ∂prob) =
        ∫ ω, ∑ k, P.p k * ‖vbar P R t ω-vlocal R t ω k‖^2 ∂prob := by
      congr 1
      funext ω
      simp_rw [norm_sub_rev]
    rw [heq]
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1/(K : ℝ) by positivity)
    apply add_le_add (le_refl _)
    convert hh using 1 <;> ring
  · have hi : (∫ ω, ‖wbar P R (t+1) ω-P.optimum‖^2 ∂prob) =
        ∫ ω, ‖vbar P R t ω-P.optimum‖^2 ∂prob :=
      integral_congr_ae ((nonsync_mean_update prob P R 1 hr t ht hs).fun_comp (fun v => ‖v-P.optimum‖^2))
    rw [hi]
    exact le_add_of_nonneg_right (by positivity)

theorem samplingII_second_moment {d N K : ℕ} (hN : 1 < N) (hK : 0 < K) (hKN : K < N)
    (v : Fin N → Vec d) (z : Vec d) :
    expectII K (fun s => ‖sampleII K v s-z‖^2) =
      ‖weightedMean (fun _ => 1/(N : ℝ)) v-z‖^2 +
        (((N : ℝ)-K)/((N : ℝ)-1))*(1/(K : ℝ))*
          ((1/(N : ℝ))*∑ k, ‖v k-weightedMean (fun _ => 1/(N : ℝ)) v‖^2) := by
  classical
  let S := (Finset.univ : Finset (Fin N)).powersetCard K
  have hc : (S.card : ℝ) ≠ 0 := by
    dsimp [S]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hKN.le))
  let q : Finset (Fin N) → ℝ := fun s => if s ∈ S then 1/(S.card : ℝ) else 0
  have hsum {V : Type} [AddCommMonoid V] [Module ℝ V] (f : Finset (Fin N) → V) :
      (∑ s, q s • f s) = expectII K f := by
    simp only [q, ite_smul, zero_smul, Finset.sum_ite_mem, expectII, Finset.smul_sum, Finset.univ_inter]
    rfl
  have hq : ∑ s, q s = 1 := by simp [q, hc]
  have hh := finite_weighted_variance_identity q hq (fun s => sampleII K v s) z
  have hmu : (∑ s, q s • sampleII K v s) = weightedMean (fun _ => 1/(N : ℝ)) v := by
    rw [hsum (fun s => sampleII K v s)]
    exact samplingII_unbiased hN hK hKN v
  rw [hmu] at hh
  simp_rw [norm_sub_rev (weightedMean (fun _ => 1/(N : ℝ)) v)] at hh
  rw [norm_sub_rev z] at hh
  have hsumR (f : Finset (Fin N) → ℝ) : (∑ s, q s * f s) = expectII K f := hsum f
  rw [hsumR, hsumR, samplingII_variance hN hK hKN] at hh
  linarith

theorem aggregationII_second_moment {Ω d N K} [MeasurableSpace Ω] (prob : Measure Ω)
    [IsProbabilityMeasure prob] (P : Problem d N) (R : FedProcess Ω d N K)
    (hn : NoiseLaw P R prob) (hr : RunLaw P R prob 2) (hN : 1 < N) (hK : 0 < K)
    (hKN : K < N) (hbal : ∀ k, P.p k = 1/(N : ℝ))
    (t : ℕ) (ht : 1 ≤ t) (hs : Sync R.E (t+1)) :
    (∫ ω, ‖wbar P R (t+1) ω-P.optimum‖^2 ∂prob) =
      (∫ ω, ‖vbar P R t ω-P.optimum‖^2 ∂prob) +
        (((N : ℝ)-K)/((N : ℝ)-1))*(1/(K : ℝ))*
          ∫ ω, ∑ k, P.p k * ‖vlocal R t ω k-vbar P R t ω‖^2 ∂prob := by
  classical
  let Y : Ω → (Fin N → Vec d) := fun ω k => vlocal R t ω k
  have hv2 (k : Fin N) : MemLp (fun ω => Y ω k) 2 prob :=
    (hn.w_L2 t k).sub ((hn.g_L2 t k).const_smul (R.eta t))
  have hy : AEMeasurable Y prob := aemeasurable_pi_lambda (fun k => (hv2 k).aestronglyMeasurable.aemeasurable)
  let S := (Finset.univ : Finset (Fin N)).powersetCard K
  have hc : (S.card : ℝ) > 0 := by
    dsimp [S]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hKN.le
  let q : Finset (Fin N) → ℝ := fun s => if s ∈ S then 1/(S.card : ℝ) else 0
  have hq : ∀ s, 0 ≤ q s := by intro s; dsimp [q]; split_ifs <;> positivity
  have hlaw : Measure.map (R.subsets (t+1)) prob = ∑ s, ENNReal.ofReal (q s) • Measure.dirac s := by
    rw [hr.subset_law rfl]
    have hcoef : ENNReal.ofReal (1/(S.card : ℝ)) = (S.card : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]
    simp only [q, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero, hcoef,
      ite_smul, zero_smul, Finset.sum_ite_mem, Finset.smul_sum, Finset.univ_inter]
    rfl
  have hf : Measurable (fun z : Finset (Fin N) × (Fin N → Vec d) => ‖sampleII K z.2 z.1-P.optimum‖^2) := by
    apply measurable_from_prod_countable_right
    intro s
    dsimp [sampleII]
    fun_prop
  have hfi (s : Finset (Fin N)) : Integrable (fun ω => ‖sampleII K (Y ω) s-P.optimum‖^2) prob := by
    have hh : MemLp (fun ω => sampleII K (Y ω) s) 2 prob :=
      (memLp_finsetSum s (fun j _ => hv2 j)).const_smul (1/(K : ℝ))
    exact (hh.sub (memLp_const P.optimum)).integrable_norm_pow (by norm_num)
  have hmix := independent_finite_integral prob (R.subsets (t+1)) Y
    (hr.subset_measurable _).aemeasurable hy (hr.subset_independent t) q hq hlaw _ hf hfi
  have heq : wbar P R (t+1) =ᵐ[prob] fun ω => sampleII K (Y ω) (R.subsets (t+1) ω) := by
    filter_upwards [ae_all_iff.mpr (hr.update t ht)] with ω hw
    dsimp [wbar, weightedMean]
    norm_num only [hs, ite_true, OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ite_false] at hw
    simp only [hw, ← Finset.sum_smul, P.p_sum, one_smul]
    rfl
  have heqi : (∫ ω, ‖wbar P R (t+1) ω-P.optimum‖^2 ∂prob) =
      ∫ ω, ‖sampleII K (Y ω) (R.subsets (t+1) ω)-P.optimum‖^2 ∂prob :=
    integral_congr_ae (heq.fun_comp (fun v => ‖v-P.optimum‖^2))
  rw [heqi, hmix]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun s _ => (hfi s).const_mul (q s))]
  have hsum (f : Finset (Fin N) → ℝ) : (∑ s, q s*f s) = expectII K f := by
    simp only [q, ite_mul, zero_mul, Finset.sum_ite_mem, expectII, smul_eq_mul, Finset.mul_sum, Finset.univ_inter]
    rfl
  simp_rw [hsum, samplingII_second_moment hN hK hKN]
  have hmean (ω : Ω) : weightedMean (fun _ => 1/(N : ℝ)) (Y ω) = vbar P R t ω := by
    simp only [vbar, weightedMean, hbal, Y]
  simp_rw [hmean]
  have hvbar2 : MemLp (vbar P R t) 2 prob := by
    change MemLp (fun ω => ∑ k, P.p k • Y ω k) 2 prob
    exact memLp_finsetSum _ (fun k _ => (hv2 k).const_smul (P.p k))
  have hi : Integrable (fun ω => ∑ k, P.p k * ‖Y ω k-vbar P R t ω‖^2) prob :=
    integrable_finsetSum _ (fun k _ => (((hv2 k).sub hvbar2).integrable_norm_pow (by norm_num)).const_mul _)
  have hweighted (ω : Ω) : (1/(N : ℝ))*(∑ k, ‖Y ω k-vbar P R t ω‖^2) =
      ∑ k, P.p k * ‖Y ω k-vbar P R t ω‖^2 := by simp only [hbal, Finset.mul_sum]
  simp_rw [hweighted]
  exact integral_add ((hvbar2.sub (memLp_const P.optimum)).integrable_norm_pow (by norm_num))
    (hi.const_mul ((((N : ℝ)-K)/((N : ℝ)-1))*(1/(K : ℝ))))

theorem prove_claim_3 : claim_3 := by
  intro Ω m prob hp d N K P R hd hN hK hbal hn hr sigma G T hT hsync he hnoise hgrad hobj
  classical
  dsimp only
  norm_num only [OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ite_false]
  obtain ⟨hKN, hN2, hpbal⟩ := hbal rfl
  have hfac : 0 ≤ ((N : ℝ)-K)/((N : ℝ)-1) := by
    apply div_nonneg
    · have : (K : ℝ) ≤ N := by exact_mod_cast hKN.le
      linarith
    · have : (1 : ℝ) ≤ N := by exact_mod_cast hN2.le
      linarith
  apply rate_with_aggregation prob P R hd hN 2 hn hr sigma G T hT he hnoise hgrad hobj
    ((((N : ℝ)-K)/((N : ℝ)-1))*(4/(K : ℝ))*(R.E : ℝ)^2*G^2) (by positivity)
  intro t ht htT
  by_cases hs : Sync R.E (t+1)
  · rw [aggregationII_second_moment prob P R hn hr hN2 hK hKN hpbal t ht hs]
    obtain ⟨hg, heta, hanti, hdouble⟩ := rate_schedule_properties P R hd hN he
    have hb := updated_dispersion_bound_from_one prob P R hn 2 hr
      (fun s hs => (heta s hs).1.le) hanti hdouble G t ht
      (fun s k hs hst => hgrad s k hs (by omega))
    have heq : (∫ ω, ∑ k, P.p k * ‖vlocal R t ω k-vbar P R t ω‖^2 ∂prob) =
        ∫ ω, ∑ k, P.p k * ‖vbar P R t ω-vlocal R t ω k‖^2 ∂prob := by
      congr 1
      funext ω
      simp_rw [norm_sub_rev]
    rw [heq]
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ (((N : ℝ)-K)/((N : ℝ)-1))*(1/(K : ℝ)) by positivity)
    apply add_le_add (le_refl _)
    convert hh using 1 <;> ring
  · have hi : (∫ ω, ‖wbar P R (t+1) ω-P.optimum‖^2 ∂prob) =
        ∫ ω, ‖vbar P R t ω-P.optimum‖^2 ∂prob :=
      integral_congr_ae ((nonsync_mean_update prob P R 2 hr t ht hs).fun_comp (fun v => ‖v-P.optimum‖^2))
    rw [hi]
    exact le_add_of_nonneg_right (by positivity)

noncomputable def scalar (x : ℝ) : Vec 1 := WithLp.toLp 2 (fun _ => x)
@[simp] theorem scalar_apply (x : ℝ) (i : Fin 1) : scalar x i = x := rfl
 theorem scalar_ext (x : Vec 1) : scalar (x 0) = x := by ext i; fin_cases i; rfl
@[simp] theorem scalar_norm (x : ℝ) : ‖scalar x‖ = |x| := by
  simp [EuclideanSpace.norm_eq, scalar, Real.sqrt_sq_eq_abs]
 theorem scalar_inner (x y : Vec 1) : inner ℝ x y = x 0 * y 0 := by
  simp [PiLp.inner_apply, mul_comm]
 theorem scalar_norm_sq (x : Vec 1) : ‖x‖^2 = (x 0)^2 := by
  rw [← scalar_ext x, scalar_norm, sq_abs]; rfl
 theorem scalar_quad_grad (a b : ℝ) (x : Vec 1) :
    HasGradientAt (fun y : Vec 1 => a / 2 * (y 0)^2 + b * y 0) (scalar (a*x 0+b)) x := by
  let l : Vec 1 →L[ℝ] ℝ := (EuclideanSpace.proj 0)
  have h := ((((l.hasFDerivAt (x := x)).pow 2).const_mul (a/2)).add ((l.hasFDerivAt (x := x)).const_mul b))
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert h using 1 <;> ext y <;> simp [scalar_inner, l] <;> ring

noncomputable def biasProblem : Problem 1 2 where
  p := fun _ => 1/2
  p_nonneg := by intro k; norm_num
  p_sum := by norm_num [Fin.sum_univ_two]
  F := fun k x => (if k = 0 then 2 else 1) / 2 * (x 0)^2 + (if k = 0 then -1 else 0) * x 0
  L := 2
  mu := 1
  L_pos := by norm_num
  mu_pos := by norm_num
  differentiable := by intro k x; exact (scalar_quad_grad _ _ x).differentiableAt
  smooth := by
    intro k x y
    rw [(scalar_quad_grad _ _ x).gradient]
    simp only [scalar_inner, scalar_apply, scalar_norm_sq, PiLp.sub_apply]
    fin_cases k <;> norm_num <;> nlinarith [sq_nonneg (y 0-x 0)]
  convex := by
    intro k x y
    rw [(scalar_quad_grad _ _ x).gradient]
    simp only [scalar_inner, scalar_apply, scalar_norm_sq, PiLp.sub_apply]
    fin_cases k <;> norm_num <;> nlinarith [sq_nonneg (y 0-x 0)]
  localMin := fun k => scalar (if k = 0 then 1/2 else 0)
  local_minimal := by
    intro k x hx
    fin_cases k <;> norm_num <;> nlinarith [sq_nonneg (x 0-1/2), sq_nonneg (x 0)]
  optimum := scalar (1/3)
  global_minimal := by
    intro x hx
    norm_num [Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0-1/3)]

theorem bias_gradient (k : Fin 2) (x : Vec 1) : gradient (biasProblem.F k) x =
    scalar ((if k = 0 then 2 else 1)*x 0+(if k = 0 then -1 else 0)) :=
  (scalar_quad_grad _ _ x).gradient

theorem scalar_iterate (a b : ℝ) (f : Vec 1 → Vec 1)
    (hf : ∀ x, (f x) 0 = a*(x 0-b)+b) (n : ℕ) (x : Vec 1) :
    (f^[n] x) 0 = a^n*(x 0-b)+b := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', hf, ih, pow_succ]; ring

theorem bias_round (E : ℕ) (eta : ℝ) (x : Vec 1) :
    (roundMap biasProblem E eta x) 0 =
      (((1-2*eta)^E+(1-eta)^E)/2)*x 0+(1-(1-2*eta)^E)/4 := by
  have h0 := scalar_iterate (1-2*eta) (1/2)
    (fun y => y-eta • gradient (biasProblem.F 0) y)
    (by intro y; rw [bias_gradient]; simp; ring) E x
  have h1 := scalar_iterate (1-eta) 0
    (fun y => y-eta • gradient (biasProblem.F 1) y)
    (by intro y; rw [bias_gradient]; simp; ring) E x
  unfold roundMap weightedMean
  rw [Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1, show biasProblem.p 0 = 1/2 from rfl, show biasProblem.p 1 = 1/2 from rfl]
  ring
theorem bias_power_difference (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (n : ℝ)*(b-a)*a^(n-1) ≤ b^n-a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hp := pow_le_pow_left₀ ha hab (n+1)
      have hh := mul_le_mul_of_nonneg_left ih ha
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at *
      calc
        _ ≤ a*((n : ℝ)+1)*(b-a)*a^n+(b-a)*a^(n+1) := by rw [pow_succ]; ring_nf; rfl
        _ ≤ a*(b^(n+1)-a^(n+1))+(b-a)*a^(n+1) := by nlinarith only [hh]
        _ ≤ a*(b^(n+1)-a^(n+1))+(b-a)*b^(n+1) := by gcongr
        _ = _ := by rw [pow_succ b (n+1), pow_succ a (n+1)]; ring
theorem sum_range_real (n : ℕ) : (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ)*((n : ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem bias_sum_bounds (E : ℕ) (hE : 1 < E) (eta : ℝ)
    (he : 0 < eta) (he' : eta < 1/(4*(E : ℝ))) :
    let A := ∑ i ∈ Finset.range E, (1-2*eta)^i
    let B := ∑ i ∈ Finset.range E, (1-eta)^i
    0 < 2*A+B ∧ 2*A+B ≤ 3*E ∧
      (E : ℝ)*((E : ℝ)-1)*eta/4 ≤ B-A := by
  dsimp only
  have hEr : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have het : eta * (4*(E : ℝ)) < 1 := (lt_div_iff₀ (by positivity)).mp he'
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE.le
  have ha : 0 ≤ 1-2*eta := by nlinarith
  have hb : 0 ≤ 1-eta := by linarith
  have hp (i : ℕ) (hi : i ≤ E) : 1/2 ≤ (1-2*eta)^i := by
    have hh := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -2*eta) i
    have hir : (i : ℝ) ≤ E := by exact_mod_cast hi
    have heq : 1+ -2*eta = 1-2*eta := by ring
    rw [heq] at hh
    nlinarith
  have hA : 0 < ∑ i ∈ Finset.range E, (1-2*eta)^i :=
    Finset.sum_pos (fun i hi => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (hp i (Finset.mem_range.mp hi).le))
      (Finset.nonempty_range_iff.mpr (by omega))
  have hB : 0 ≤ ∑ i ∈ Finset.range E, (1-eta)^i := Finset.sum_nonneg (fun _ _ => pow_nonneg hb _)
  have hAu : (∑ i ∈ Finset.range E, (1-2*eta)^i) ≤ E := by
    calc _ ≤ ∑ i ∈ Finset.range E, (1 : ℝ) := Finset.sum_le_sum (fun i _ => pow_le_one₀ ha (by linarith))
         _ = _ := by simp
  have hBu : (∑ i ∈ Finset.range E, (1-eta)^i) ≤ E := by
    calc _ ≤ ∑ i ∈ Finset.range E, (1 : ℝ) := Finset.sum_le_sum (fun i _ => pow_le_one₀ hb (by linarith))
         _ = _ := by simp
  refine ⟨by linarith, by linarith, ?_⟩
  have hd (i : ℕ) (hi : i ∈ Finset.range E) : (i : ℝ)*eta/2 ≤ (1-eta)^i-(1-2*eta)^i := by
    have hh := bias_power_difference (1-2*eta) (1-eta) ha (by linarith) i
    have hl := mul_le_mul_of_nonneg_left (hp (i-1) (by have := Finset.mem_range.mp hi; omega))
      (show 0 ≤ (i : ℝ)*eta by positivity)
    nlinarith
  have hs := Finset.sum_le_sum hd
  rw [Finset.sum_sub_distrib] at hs
  have hi : (∑ i ∈ Finset.range E, (i : ℝ)*eta/2) = (E : ℝ)*((E : ℝ)-1)*eta/4 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [sum_range_real]; ring
  rw [hi] at hs
  exact hs
theorem prove_claim_4 : claim_4 := by
  refine ⟨1, 2, biasProblem, by norm_num, by norm_num, ?_, ?_⟩
  · intro h
    have hh := congrArg (fun x : Vec 1 => x 0) h
    norm_num [biasProblem] at hh
  intro E hE
  have hEr : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  refine ⟨1/12, min (1/4) (1/(4*(E : ℝ))), by norm_num, by positivity, ?_⟩
  intro eta he he0
  have he4 : eta < 1/4 := he0.trans_le (min_le_left _ _)
  have heE : eta < 1/(4*(E : ℝ)) := he0.trans_le (min_le_right _ _)
  let a := 1-2*eta
  let b := 1-eta
  let A := ∑ i ∈ Finset.range E, a^i
  let B := ∑ i ∈ Finset.range E, b^i
  let D := 2*A+B
  obtain ⟨hD, hDu, hdiff⟩ := bias_sum_bounds E hE eta he heE
  change 0 < D at hD
  change D ≤ 3*E at hDu
  change (E : ℝ)*((E : ℝ)-1)*eta/4 ≤ B-A at hdiff
  have hA : 2*eta*A = 1-a^E := by
    have hh := geom_sum_mul a E
    change A*(a-1) = a^E-1 at hh
    dsimp [a] at *; nlinarith
  have hB : eta*B = 1-b^E := by
    have hh := geom_sum_mul b E
    change B*(b-1) = b^E-1 at hh
    dsimp [b] at *; nlinarith
  let r := (a^E+b^E)/2
  let l := A/D
  have hr0 : 0 ≤ r := by
    exact div_nonneg (add_nonneg (pow_nonneg (by dsimp [a]; linarith) _) (pow_nonneg (by dsimp [b]; linarith) _)) (by norm_num)
  have hr1 : r < 1 := by
    have hpa : a^E < 1 := pow_lt_one₀ (by dsimp [a]; linarith) (by dsimp [a]; linarith) (by omega)
    have hpb : b^E < 1 := pow_lt_one₀ (by dsimp [b]; linarith) (by dsimp [b]; linarith) (by omega)
    dsimp [r]; linarith
  have hfix : r*l+(1-a^E)/4 = l := by
    dsimp [l, r]
    apply (eq_div_iff (ne_of_gt hD)).mpr
    have heq : (1-a^E)/4 = eta*A/2 := by linarith
    rw [heq]
    field_simp
    have hd : a^E+b^E+D*eta = 2 := by dsimp [D]; nlinarith [hA, hB]
    nlinarith [congrArg (fun z => A*z) hd]
  have hf (x : Vec 1) : (roundMap biasProblem E eta x) 0 = r*(x 0-l)+l := by
    rw [bias_round]
    change r*x 0+(1-a^E)/4 = _
    nlinarith [hfix]
  refine ⟨scalar l, ?_, ?_⟩
  · intro x
    have hs := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (x 0-l)).add_const l
    have hc : Continuous scalar := by unfold scalar; fun_prop
    have ht := hc.continuousAt.tendsto.comp hs
    simp only [zero_mul, zero_add] at ht
    convert ht using 1
    funext t
    rw [← scalar_ext ((roundMap biasProblem E eta)^[t] x), scalar_iterate r l _ hf]
    rfl
  · have hlow : ((E : ℝ)-1)*eta/36 ≤ 1/3-l := by
      have hid : 1/3-l = (B-A)/(3*D) := by dsimp [l]; field_simp; dsimp [D]; ring
      rw [hid]
      apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 36) (by positivity : 0 < 3*D)).mpr
      have hnon : 0 ≤ ((E : ℝ)-1)*eta := by
        have : (1 : ℝ) ≤ E := by exact_mod_cast hE.le
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hDu hnon]
    have hn : ‖scalar l-biasProblem.optimum‖ = |l-1/3| := by
      change ‖scalar l-scalar (1/3)‖ = _
      have hh : scalar l-scalar (1/3) = scalar (l-1/3) := by ext i; rfl
      rw [hh, scalar_norm]
    rw [hn]
    have hop : ‖biasProblem.optimum‖ = 1/3 := by change ‖scalar (1/3)‖ = _; norm_num
    rw [hop]
    have hh := neg_le_abs (l-1/3)
    nlinarith


noncomputable def cc_m3 : Measure (Fin 3) :=
  ((1/100 : NNReal) : ℝ≥0∞) • Measure.dirac 0 + ((1/100 : NNReal) : ℝ≥0∞) • Measure.dirac 1 + ((98/100 : NNReal) : ℝ≥0∞) • Measure.dirac 2
noncomputable def cc_m2 : Measure (Fin 2) :=
  ((1/2 : NNReal) : ℝ≥0∞) • Measure.dirac 0 + ((1/2 : NNReal) : ℝ≥0∞) • Measure.dirac 1
instance : IsProbabilityMeasure cc_m3 := ⟨by
  apply (ENNReal.toReal_eq_one_iff _).mp
  norm_num [cc_m3, add_apply, smul_apply]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
instance : IsProbabilityMeasure cc_m2 := ⟨by
  apply (ENNReal.toReal_eq_one_iff _).mp
  norm_num [cc_m2, add_apply, smul_apply, ENNReal.toReal_add, ENNReal.toReal_div]⟩
abbrev cc_Atom := (Fin 3 × Fin 3) × Fin 2
noncomputable def cc_prob : Measure cc_Atom := (cc_m3.prod cc_m3).prod cc_m2
instance : IsProbabilityMeasure cc_prob := inferInstanceAs (IsProbabilityMeasure ((cc_m3.prod cc_m3).prod cc_m2))

theorem cc_finite_L2 {α V : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] (μ : Measure α) [IsFiniteMeasure μ] (f : α → V) : MemLp f 2 μ := by
  classical
  apply (memLp_const (∑ a, ‖f a‖) : MemLp (fun _ : α => (∑ a, ‖f a‖)) 2 μ).mono'
    (measurable_of_countable f).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun a => by
    exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a))

theorem cc_finite_int {α V : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] (μ : Measure α) [IsFiniteMeasure μ] (f : α → V) : Integrable f μ :=
  (cc_finite_L2 μ f).integrable (by norm_num)

theorem cc_integral_prob {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (f : cc_Atom → V) :
    (∫ ω, f ω ∂cc_prob) = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 2,
      ((if a = 2 then 98/100 else 1/100 : ℝ)*(if b = 2 then 98/100 else 1/100)*(1/2)) • f ((a,b),c) := by
  rw [integral_fintype (cc_finite_int cc_prob f)]
  simp only [Fintype.sum_prod_type, cc_prob, ← Set.singleton_prod_singleton, Measure.prod_prod]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, cc_m3, cc_m2, add_apply, smul_apply, ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_div]

noncomputable def cc_P : Problem 1 2 where
  p := fun _ => 1/2
  p_nonneg := by intro k; norm_num
  p_sum := by norm_num [Fin.sum_univ_two]
  F := fun _ x => 1/2*(x 0)^2+0*x 0
  L := 1
  mu := 1
  L_pos := by norm_num
  mu_pos := by norm_num
  differentiable := by intro k x; exact (scalar_quad_grad 1 0 x).differentiableAt
  smooth := by
    intro k x y
    rw [(scalar_quad_grad 1 0 x).gradient]
    simp only [scalar_inner, scalar_apply, scalar_norm_sq, PiLp.sub_apply]
    nlinarith
  convex := by
    intro k x y
    rw [(scalar_quad_grad 1 0 x).gradient]
    simp only [scalar_inner, scalar_apply, scalar_norm_sq, PiLp.sub_apply]
    nlinarith
  localMin := fun _ => 0
  local_minimal := by intro k x hx; simp; positivity
  optimum := 0
  global_minimal := by intro x hx; norm_num [Fin.sum_univ_two]; positivity

theorem cc_grad (k : Fin 2) (x : Vec 1) : gradient (cc_P.F k) x = x := by
  have h := (scalar_quad_grad 1 0 x).gradient
  simpa only [cc_P, one_mul, add_zero, scalar_ext] using h

def cc_val : Fin 3 → ℝ := ![5,-5,0]
noncomputable def cc_X (k : Fin 2) (ω : cc_Atom) : Vec 1 := scalar (if k = 0 then cc_val ω.1.1 else cc_val ω.1.2)
noncomputable def cc_W (t : ℕ) (ω : cc_Atom) : Vec 1 := if t = 2 then -cc_X ω.2 ω else 0
noncomputable def cc_R : FedProcess cc_Atom 1 2 1 where
  w := fun t _ => cc_W t
  g := fun t k ω => if t = 1 then cc_X k ω else cc_W t ω
  eta := fun _ => 1
  E := 1
  E_pos := by norm_num
  indices := fun _ ω _ => ω.2
  subsets := fun _ ω => {ω.2}

@[simp] theorem cc_local_one (ω : cc_Atom) (k : Fin 2) : vlocal cc_R 1 ω k = -cc_X k ω := by simp [vlocal, cc_R, cc_W]
@[simp] theorem cc_local_other (t : ℕ) (ht : t ≠ 1) (ω : cc_Atom) (k : Fin 2) : vlocal cc_R t ω k = 0 := by simp [vlocal, cc_R, ht]
@[simp] theorem cc_noise_one (ω : cc_Atom) (k : Fin 2) : noise cc_P cc_R 1 k ω = cc_X k ω := by simp [noise, cc_R, cc_grad, cc_W]
@[simp] theorem cc_noise_other (t : ℕ) (ht : t ≠ 1) (ω : cc_Atom) (k : Fin 2) : noise cc_P cc_R t k ω = 0 := by simp [noise, cc_R, cc_grad, ht]

theorem cc_mean_X (k : Fin 2) : (∫ ω, cc_X k ω ∂cc_prob) = 0 := by
  rw [cc_integral_prob]
  apply PiLp.ext
  intro i
  fin_cases k <;> fin_cases i <;>
    norm_num [Fin.sum_univ_succ, cc_X, cc_val, PiLp.add_apply, PiLp.smul_apply]

theorem cc_cross_X (i j : Fin 2) (hij : i ≠ j) : (∫ ω, inner ℝ (cc_X i ω) (cc_X j ω) ∂cc_prob) = 0 := by
  rw [cc_integral_prob]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, cc_X, cc_val, scalar_inner] at *

def cc_history (t : ℕ) : MeasurableSpace cc_Atom := if t ≤ 1 then ⊥ else inferInstance

noncomputable def cc_noiseLaw : NoiseLaw cc_P cc_R cc_prob where
  history := cc_history
  history_le := by intro t; dsimp [cc_history]; split_ifs <;> simp
  increasing := by
    intro s t hst
    dsimp [cc_history]
    split_ifs <;> simp_all <;> omega
  adapted := by
    intro t k
    by_cases ht : t ≤ 1
    · have hh : cc_R.w t k = fun _ => 0 := by funext ω; simp [cc_R, cc_W, show t ≠ 2 by omega]
      rw [hh]; exact stronglyMeasurable_const
    · change StronglyMeasurable[cc_history t] (cc_W t)
      rw [show cc_history t = (inferInstance : MeasurableSpace cc_Atom) from by simp [cc_history, ht]]
      exact (measurable_of_countable _).stronglyMeasurable
  g_L2 := fun t k => cc_finite_L2 cc_prob _
  grad_L2 := fun t k => cc_finite_L2 cc_prob _
  w_L2 := fun t k => cc_finite_L2 cc_prob _
  unbiased := by
    intro t k
    by_cases ht : t ≤ 1
    · have hh : cc_history t = ⊥ := by simp [cc_history, ht]
      rw [hh, condExp_bot]
      by_cases ht1 : t = 1
      · subst t
        change (fun _ => ∫ ω, cc_X k ω ∂cc_prob) =ᵐ[cc_prob] _
        rw [cc_mean_X]
        exact Filter.Eventually.of_forall (fun ω => by simp [cc_R, cc_W, cc_grad])
      · have hz : cc_R.g t k = fun _ => 0 := by funext ω; simp [cc_R, cc_W, ht1, show t ≠ 2 by omega]
        rw [hz, integral_zero]
        exact Filter.Eventually.of_forall (fun ω => by simp [cc_R, cc_W, cc_grad, show t ≠ 2 by omega])
    · have hh : cc_history t = (inferInstance : MeasurableSpace cc_Atom) := by simp [cc_history, ht]
      rw [hh, condExp_of_stronglyMeasurable le_rfl (measurable_of_countable _).stronglyMeasurable (cc_finite_int cc_prob _)]
      exact Filter.Eventually.of_forall (fun ω => by simp [cc_R, cc_grad, show t ≠ 1 by omega])
  orthogonal := by
    intro t i j hij
    by_cases ht : t = 1
    · subst t; simp only [cc_noise_one]; exact cc_cross_X i j hij
    · simp [cc_noise_other t ht]
  inner_integrable := fun t i j => cc_finite_int cc_prob _
theorem cc_index_distribution (t : ℕ) : Measure.map (cc_R.indices t) cc_prob =
    ∑ s : Fin 1 → Fin 2, ENNReal.ofReal (∏ j, cc_P.p (s j)) • Measure.dirac s := by
  have he : cc_R.indices t = (fun c : Fin 2 => fun _ : Fin 1 => c) ∘ (Prod.snd : cc_Atom → Fin 2) := rfl
  rw [he, ← Measure.map_map (measurable_of_countable _) measurable_snd]
  change Measure.map _ (Measure.map Prod.snd ((cc_m3.prod cc_m3).prod cc_m2)) = _
  rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hs := (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp
    (fun s : Fin 1 → Fin 2 => ENNReal.ofReal (∏ j, cc_P.p (s j)) • Measure.dirac s)
  rw [← hs]
  have hu (c : Fin 2) : (uniqueElim c : Fin 1 → Fin 2) = fun _ => c := by
    funext i
    have hi : i = default := Subsingleton.elim _ _
    subst i
    exact (Equiv.funUnique (Fin 1) (Fin 2)).apply_symm_apply c
  norm_num [cc_m2, hu, Measure.map_add _ _ (measurable_of_countable _), Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_dirac, ENNReal.ofReal_div_of_pos, uniqueElim, Fin.sum_univ_two, Fin.prod_univ_one, cc_P]

theorem cc_index_indep (t : ℕ) : IndepFun (cc_R.indices (t+1)) (fun ω k => vlocal cc_R t ω k) cc_prob := by
  by_cases ht : t = 1
  · subst t
    have hh := (indepFun_prod (μ := cc_m3.prod cc_m3) (ν := cc_m2)
      (X := fun ab : Fin 3 × Fin 3 => fun k : Fin 2 => -scalar (if k = 0 then cc_val ab.1 else cc_val ab.2))
      (Y := fun c : Fin 2 => fun _ : Fin 1 => c)
      (measurable_of_countable _) (measurable_of_countable _)).symm
    simp only [cc_local_one]
    exact hh
  · have he : (fun ω k => vlocal cc_R t ω k) = fun _ => (0 : Fin 2 → Vec 1) := by
      funext ω k; exact cc_local_other t ht ω k
    rw [he]; exact indepFun_const_right _ _

theorem cc_subset_indep (t : ℕ) : IndepFun (cc_R.subsets (t+1)) (fun ω k => vlocal cc_R t ω k) cc_prob := by
  by_cases ht : t = 1
  · subst t
    have hh := (indepFun_prod (μ := cc_m3.prod cc_m3) (ν := cc_m2)
      (X := fun ab : Fin 3 × Fin 3 => fun k : Fin 2 => -scalar (if k = 0 then cc_val ab.1 else cc_val ab.2))
      (Y := fun c : Fin 2 => ({c} : Finset (Fin 2)))
      (measurable_of_countable _) (measurable_of_countable _)).symm
    simp only [cc_local_one]
    exact hh
  · have he : (fun ω k => vlocal cc_R t ω k) = fun _ => (0 : Fin 2 → Vec 1) := by
      funext ω k; exact cc_local_other t ht ω k
    rw [he]; exact indepFun_const_right _ _

theorem cc_runLaw : RunLaw cc_P cc_R cc_prob 1 where
  initial := by intro i j; rfl
  update := by
    intro t ht k
    apply Filter.Eventually.of_forall
    intro ω
    have hs : Sync cc_R.E (t+1) := ⟨by omega, by simp [cc_R]⟩
    simp only [hs, ite_true, Nat.one_ne_zero, ite_false]
    by_cases ht1 : t = 1
    · subst t; simp only [sampleI, Fin.sum_univ_one, Nat.cast_one, div_self (by norm_num : (1 : ℝ) ≠ 0), one_smul, cc_local_one]; rfl
    · have hv : vlocal cc_R t ω = 0 := by funext k; exact cc_local_other t ht1 ω k
      rw [hv]; simp [sampleI, cc_R, cc_W, show t+1 ≠ 2 by omega]
  index_measurable := fun _ => measurable_of_countable _
  subset_measurable := fun _ => measurable_of_countable _
  index_independent := cc_index_indep
  subset_independent := cc_subset_indep
  index_law := fun _ => cc_index_distribution
  subset_law := by intro h; omega

theorem cc_gradient_moment (k : Fin 2) : (∫ ω, ‖cc_R.g 1 k ω‖^2 ∂cc_prob) = 1/2 := by
  rw [cc_integral_prob]
  fin_cases k <;> norm_num [cc_R, cc_X, cc_val, Fin.sum_univ_succ, scalar_norm, smul_eq_mul]

theorem cc_atom_positive : cc_prob {((0,1),0)} ≠ 0 := by
  simp only [cc_prob, ← Set.singleton_prod_singleton, Measure.prod_prod]
  norm_num [cc_m3, cc_m2, add_apply, smul_apply]


noncomputable def cc_atomWeight (ω : cc_Atom) : ℝ :=
  (if ω.1.1 = 2 then 98/100 else 1/100)*(if ω.1.2 = 2 then 98/100 else 1/100)*(1/2)

theorem cc_atomic_representation : cc_prob = ∑ ω : cc_Atom, ENNReal.ofReal (cc_atomWeight ω) • Measure.dirac ω := by
  conv_lhs => rw [← Measure.sum_smul_dirac cc_prob, Measure.sum_fintype]
  apply Finset.sum_congr rfl
  rintro ⟨⟨a,b⟩,c⟩ hω
  congr 1
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [cc_prob, cc_atomWeight, ← Set.singleton_prod_singleton, Measure.prod_prod,
      cc_m3, cc_m2, add_apply, smul_apply, ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_div]

theorem cc_exceptional_atom_mass : cc_prob {((0,1),0)} = ENNReal.ofReal (1/20000) := by
  have hh := congrArg (fun μ : Measure cc_Atom => μ {((0,1),0)}) cc_atomic_representation
  rw [← Measure.sum_fintype, Measure.sum_smul_dirac_singleton] at hh
  norm_num only [cc_atomWeight, Fin.isValue, show ¬(0 : Fin 3) = 2 by decide,
    show ¬(1 : Fin 3) = 2 by decide, ite_false] at hh
  convert hh using 1 <;> norm_num

theorem cc_all_gradient_moments (t : ℕ) (k : Fin 2) :
    (∫ ω, ‖cc_R.g t k ω‖^2 ∂cc_prob) ≤ 1/2 := by
  by_cases ht1 : t = 1
  · subst t; exact (cc_gradient_moment k).le
  by_cases ht2 : t = 2
  · subst t
    rw [cc_integral_prob]
    norm_num [cc_R, cc_W, ht1, cc_X, cc_val, Fin.sum_univ_succ, scalar_norm, smul_eq_mul]
  · have hh : cc_R.g t k = fun _ => 0 := by funext ω; simp [cc_R, cc_W, ht1, ht2]
    rw [hh]; norm_num


theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  let R := cc_R
  let P := cc_P
  have hb := h cc_Atom cc_prob 1 2 1 P R
    cc_noiseLaw (by norm_num) 1 (Or.inl rfl) cc_runLaw
    (by intro h; omega) (by intro s; norm_num [R, cc_R])
    (by intro s t hst; rfl) (by intro s; norm_num [R, cc_R])
    1 1 (by norm_num) ⟨by norm_num, by simp [R, cc_R]⟩
    (by intro s k hs hs1; have he : s = 1 := by omega
        subst s; change (∫ ω, ‖cc_R.g 1 k ω‖^2 ∂cc_prob) ≤ 1^2
        rw [cc_gradient_moment]; norm_num)
  have hatom := (ae_iff_of_countable.mp hb) ((0,1),0) cc_atom_positive
  simp only [ite_true] at hatom
  have hs := samplingI_variance (K := 1) P.p P.p_sum (by norm_num : 0 < 1)
    (vlocal R 1 ((0,1),0))
  have hval : expectI P.p (fun s : Fin 1 → Fin 2 =>
      ‖vbar P R 1 ((0,1),0)-sampleI (vlocal R 1 ((0,1),0)) s‖^2) = 25 := by
    change expectI P.p (fun s : Fin 1 → Fin 2 => ‖weightedMean P.p (vlocal R 1 ((0,1),0))-sampleI (vlocal R 1 ((0,1),0)) s‖^2) = 25
    simp_rw [norm_sub_rev (weightedMean P.p (vlocal R 1 ((0,1),0)))]
    rw [hs]
    norm_num [weightedMean, R, P, cc_P, cc_local_one,
      cc_X, cc_val,
      Fin.sum_univ_two, scalar_norm_sq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
  rw [hval] at hatom
  norm_num [R, cc_R] at hatom

end Audit.A3908
