import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

abbrev ShannonWord (a n : ℕ) := Fin n → Fin a

structure ShannonDMC (a b : ℕ) where
  entry : Fin a → Fin b → ℝ
  nonnegative : ∀ x y, 0 ≤ entry x y
  row_sum : ∀ x, ∑ y, entry x y = 1

def shannonProbability {a : ℕ} (p : Fin a → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

noncomputable def shannonEntropy {a : ℕ} (p : Fin a → ℝ) : ℝ :=
  (∑ x, Real.negMulLog (p x)) / Real.log 2

noncomputable def shannonDMCInfo {a b : ℕ} (N : ShannonDMC a b) (p : Fin a → ℝ) : ℝ :=
  shannonEntropy (fun y => ∑ x, p x * N.entry x y) - ∑ x, p x * shannonEntropy (N.entry x)

noncomputable def shannonDMCCapacity {a b : ℕ} (N : ShannonDMC a b) : ℝ :=
  sSup {v | ∃ p, shannonProbability p ∧ v = shannonDMCInfo N p}

def shannonDMCTensor {a b n : ℕ} (N : ShannonDMC a b) (x : ShannonWord a n) (y : ShannonWord b n) : ℝ :=
  ∏ i, N.entry (x i) (y i)

structure ShannonSimulation (a b n : ℕ) (R : Type) [MeasurableSpace R] where
  encode : ShannonWord a n → R → List Bool
  decode : R → List Bool → ShannonWord b n
  code_measurable : ∀ x, @Measurable R (List Bool) _ ⊤ (encode x)
  output_measurable : ∀ x, Measurable (fun r => decode r (encode x r))

def shannonExact {a b n : ℕ} {R : Type} [MeasurableSpace R] (μ : Measure R)
    (N : ShannonDMC a b) (S : ShannonSimulation a b n R) : Prop :=
  ∀ (x : ShannonWord a n) (y : ShannonWord b n),
    μ {r | S.decode r (S.encode x r) = y} = ENNReal.ofReal (shannonDMCTensor N x y)

noncomputable def shannonTail {a b n : ℕ} {R : Type} [MeasurableSpace R] (μ : Measure R)
    (S : ShannonSimulation a b n R) (source : ShannonWord a n → ℝ≥0∞) (bound : ℝ) : ℝ≥0∞ :=
  ∫⁻ r, ∑ x, if bound < ((S.encode x r).length : ℝ) then source x else 0 ∂μ

def shannonClassicalReversePrinted : Prop :=
  ∀ (a b : ℕ), 0 < a → 0 < b → ∀ (N : ShannonDMC a b) (epsilon : ℝ), 0 < epsilon →
    ∃ (R : Type) (meas : MeasurableSpace R), letI := meas
      ∃ μ : Measure R, IsProbabilityMeasure μ ∧ ∃ S : (n : ℕ) → ShannonSimulation a b n R,
      (∀ n, shannonExact μ N (S n)) ∧
      Tendsto (fun n => sSup {v | ∃ x : ShannonWord a n,
        v = μ {r | (n : ℝ) * (shannonDMCCapacity N + epsilon) < ((S n).encode x r).length}})
        atTop (𝓝 0)

def shannonSameMarginals {a : ℕ} (source : (n : ℕ) → ShannonWord a n → ℝ≥0∞) (q : Fin a → ℝ) : Prop :=
  (∀ n, ∑ x, source n x = 1) ∧
  ∀ (n : ℕ) (i : Fin n) (b : Fin a), ∑ x ∈ Finset.univ.filter (fun x => x i = b),
    source n x = ENNReal.ofReal (q b)

def shannonConstrainedReversePrinted : Prop :=
  ∀ (a b : ℕ), 0 < a → 0 < b → ∀ (N : ShannonDMC a b) (q : Fin a → ℝ), shannonProbability q →
    ∀ source : (n : ℕ) → ShannonWord a n → ℝ≥0∞, shannonSameMarginals source q →
    ∃ (R : Type) (meas : MeasurableSpace R), letI := meas
      ∃ μ : Measure R, IsProbabilityMeasure μ ∧ ∃ S : (n : ℕ) → ShannonSimulation a b n R,
      (∀ n, shannonExact μ N (S n)) ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        Tendsto (fun n => shannonTail μ (S n) (source n) ((n : ℝ) * (shannonDMCInfo N q + epsilon)))
          atTop (𝓝 0)

def shannonIdentity (a : ℕ) : ShannonDMC a a where
  entry x y := if x = y then 1 else 0
  nonnegative x y := by split <;> norm_num
  row_sum x := by simp

theorem shannonIdentityTensorDiagonal (n a : ℕ) (x : ShannonWord a n) :
    shannonDMCTensor (shannonIdentity a) x x = 1 := by simp [shannonDMCTensor, shannonIdentity]

theorem shannonIdentityInfo {a : ℕ} (p : Fin a → ℝ) :
    shannonDMCInfo (shannonIdentity a) p = shannonEntropy p := by
  classical
  simp [shannonDMCInfo, shannonIdentity, shannonEntropy, mul_ite, Real.negMulLog]

def shannonShortCodes : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => insert [] (((shannonShortCodes n).image (List.cons false)) ∪
      ((shannonShortCodes n).image (List.cons true)))

theorem shannonShortCodesMem (n : ℕ) (z : List Bool) : z ∈ shannonShortCodes n ↔ z.length ≤ n := by
  induction n generalizing z with
  | zero => cases z <;> simp [shannonShortCodes]
  | succ n ih =>
    cases z with
    | nil => simp [shannonShortCodes]
    | cons b l => cases b <;> simp [shannonShortCodes, ih]

theorem shannonShortCodesBound (n : ℕ) : (shannonShortCodes n).card + 1 ≤ 2 ^ (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h0 := Finset.card_insert_le []
      (((shannonShortCodes n).image (List.cons false)) ∪ ((shannonShortCodes n).image (List.cons true)))
    have h1 := Finset.card_union_le ((shannonShortCodes n).image (List.cons false))
      ((shannonShortCodes n).image (List.cons true))
    have h2 := Finset.card_image_le (f := List.cons false) (s := shannonShortCodes n)
    have h3 := Finset.card_image_le (f := List.cons true) (s := shannonShortCodes n)
    change (insert [] (((shannonShortCodes n).image (List.cons false)) ∪
      ((shannonShortCodes n).image (List.cons true)))).card + 1 ≤ 2 ^ (n+1+1)
    rw [pow_succ]
    omega

theorem shannonExactIdentityAE {a n : ℕ} {R : Type} [MeasurableSpace R] (μ : Measure R)
    [IsProbabilityMeasure μ] (S : ShannonSimulation a a n R) (hS : shannonExact μ (shannonIdentity a) S) :
    ∀ᵐ r ∂μ, ∀ x, S.decode r (S.encode x r) = x := by
  rw [ae_all_iff]
  intro x
  have h := hS x x
  rw [shannonIdentityTensorDiagonal, ENNReal.ofReal_one] at h
  exact (mem_ae_iff_prob_eq_one ((S.output_measurable x) (MeasurableSet.singleton x))).mpr h

theorem shannonBinaryWordCard (n : ℕ) : Fintype.card (ShannonWord 2 n) = 2^n := by
  simp [ShannonWord]

theorem shannonManyLongCodes {n b : ℕ} (h : b+2 ≤ n)
    (code : ShannonWord 2 n → List Bool) (hi : Function.Injective code) :
    2^(n-1) ≤ (Finset.univ.filter (fun x => b < (code x).length)).card := by
  let small := Finset.univ.filter (fun x : ShannonWord 2 n => (code x).length ≤ b)
  let large := Finset.univ.filter (fun x : ShannonWord 2 n => b < (code x).length)
  have himg : small.image code ⊆ shannonShortCodes b := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (shannonShortCodesMem b _).mpr (Finset.mem_filter.mp hx).2
  have hc := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ hi] at hc
  have hp := shannonShortCodesBound b
  have hp' : 2^(b+1) ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : small.card + large.card = 2^n := by
    simpa [small, large, shannonBinaryWordCard, not_le] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ShannonWord 2 n)))
        (fun x => (code x).length ≤ b)
  have hn : 2^n = 2^(n-1) * 2 := by
    conv_lhs => rw [show n = n-1+1 from by omega, pow_succ]
  change 2^(n-1) ≤ large.card
  omega

noncomputable def shannonBiasedBit (b : Fin 2) : ℝ := if b = 0 then 3/4 else 1/4

noncomputable def shannonMixture (n : ℕ) (x : ShannonWord 2 n) : ℝ≥0∞ :=
  (2^(n+1) : ℝ≥0∞)⁻¹ + if x = 0 then 2⁻¹ else 0

theorem shannonBiasedRateLTOne : shannonDMCInfo (shannonIdentity 2) shannonBiasedBit < 1 := by
  rw [shannonIdentityInfo]
  have hEntropy : (∑ x, Real.negMulLog (shannonBiasedBit x)) = Real.binEntropy (1/4) := by
    rw [Fin.sum_univ_two, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    norm_num [shannonBiasedBit, add_comm]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold shannonEntropy
  rw [hEntropy, div_lt_iff₀ hlog, one_mul]
  exact Real.binEntropy_lt_log_two.mpr (by norm_num)

def shannonOtherBit (b : Fin 2) : Fin 2 := 1 - b

def shannonFlipAt {n : ℕ} (i : Fin n) (x : ShannonWord 2 n) : ShannonWord 2 n :=
  Function.update x i (shannonOtherBit (x i))

theorem shannonOtherBitDistinct (a b : Fin 2) : a ≠ b ↔ a = shannonOtherBit b := by
  revert a b
  decide

theorem shannonFlipInvolutive {n : ℕ} (i : Fin n) : Function.Involutive (shannonFlipAt i) := by
  have hbit : ∀ b : Fin 2, shannonOtherBit (shannonOtherBit b) = b := by decide
  intro x
  funext j
  by_cases hij : j = i
  · subst j
    simp [shannonFlipAt, hbit]
  · simp [shannonFlipAt, Function.update_of_ne hij]

theorem shannonEqualBinarySlices {n : ℕ} (i : Fin n) (b : Fin 2) :
    (Finset.univ.filter (fun x : ShannonWord 2 n => x i = b)).card = 2^(n-1) := by
  classical
  let s := Finset.univ.filter (fun x : ShannonWord 2 n => x i = b)
  let t := Finset.univ.filter (fun x : ShannonWord 2 n => x i ≠ b)
  have hm (x : ShannonWord 2 n) : shannonFlipAt i x i = shannonOtherBit (x i) := by
    simp [shannonFlipAt]
  have hc : s.card = t.card := by
    apply Finset.card_bij (fun x _ => shannonFlipAt i x)
    · intro x hx
      have hx' : x i = b := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (shannonOtherBitDistinct _ b).mpr ((hm x).trans (congrArg _ hx'))⟩
    · intro x _ y _ h
      exact (shannonFlipInvolutive i).injective h
    · intro y hy
      have hbit : ∀ b : Fin 2, shannonOtherBit (shannonOtherBit b) = b := by decide
      have hy' := (shannonOtherBitDistinct (y i) b).mp (Finset.mem_filter.mp hy).2
      have hx' : shannonFlipAt i y i = b := by rw [hm, hy', hbit]
      exact ⟨shannonFlipAt i y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, shannonFlipInvolutive i y⟩
  have hsum : s.card + t.card = 2^n := by
    simpa [s,t,shannonBinaryWordCard] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ShannonWord 2 n))) (fun x => x i = b)
  have hn : 2^n = 2^(n-1) * 2 := by
    conv_lhs => rw [show n = n-1+1 from by have hi := i.isLt; omega, pow_succ]
  change s.card = 2^(n-1)
  omega

theorem shannonMixtureUniformFourth (n : ℕ) (hn : 0 < n) :
    (2^(n-1) : ℝ≥0∞) * (2^(n+1) : ℝ≥0∞)⁻¹ = 1/4 := by
  have h : 2^(n+1) = (2 : ℝ≥0∞)^(n-1) * 4 := by
    calc
      _ = (2 : ℝ≥0∞)^((n-1)+2) := by congr 1; omega
      _ = _ := by rw [pow_add]; norm_num
  have hne : (2 : ℝ≥0∞)^(n-1) ≠ 0 := by positivity
  have htop : (2 : ℝ≥0∞)^(n-1) ≠ ⊤ := by simp
  rw [h, ENNReal.mul_inv (Or.inl hne) (Or.inl htop), ← mul_assoc, ENNReal.mul_inv_cancel hne htop]
  simp [one_div]

theorem shannonMixtureSameMarginals : shannonSameMarginals shannonMixture shannonBiasedBit := by
  classical
  constructor
  · intro n
    rw [show (∑ x, shannonMixture n x) = (∑ _ : ShannonWord 2 n, (2^(n+1) : ℝ≥0∞)⁻¹) +
        ∑ x : ShannonWord 2 n, (if x = 0 then (2 : ℝ≥0∞)⁻¹ else 0) from by
      simp [shannonMixture, Finset.sum_add_distrib]]
    rw [Finset.sum_const, Finset.card_univ, shannonBinaryWordCard]
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hne : (2 : ℝ≥0∞)^n ≠ 0 := by positivity
    have htop : (2 : ℝ≥0∞)^n ≠ ⊤ := by simp
    rw [pow_succ, ENNReal.mul_inv (Or.inl hne) (Or.inl htop), ← mul_assoc,
      ENNReal.mul_inv_cancel hne htop, one_mul, ← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp)
  · intro n i b
    let s := Finset.univ.filter (fun x : ShannonWord 2 n => x i = b)
    change (∑ x ∈ s, shannonMixture n x) = ENNReal.ofReal (shannonBiasedBit b)
    simp only [shannonMixture, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [show s.card = 2^(n-1) from shannonEqualBinarySlices i b]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [shannonMixtureUniformFourth n (by have h := i.isLt; omega), Finset.sum_ite_eq']
    have h0 : 0 ∈ s ↔ b = 0 := by simp [s, eq_comm]
    by_cases hz : b = 0
    · rw [ite_eq_left (h0.mpr hz)]
      have h : ((1/4 + 1/2 : ℝ)) = 3/4 := by norm_num
      rw [shannonBiasedBit, ite_eq_left hz, ← h, ENNReal.ofReal_add (by norm_num) (by norm_num)]
      simp [ENNReal.ofReal_div_of_pos, one_div]
    · rw [ite_eq_right (fun hs => hz (h0.mp hs)), add_zero]
      simp [shannonBiasedBit, hz, ENNReal.ofReal_div_of_pos]

theorem shannonMixtureUniformLower (n : ℕ) (x : ShannonWord 2 n) :
    (2^(n+1) : ℝ≥0∞)⁻¹ ≤ shannonMixture n x := le_self_add

theorem shannonMixtureTailLower {n b : ℕ} {R : Type} [MeasurableSpace R] (μ : Measure R)
    [IsProbabilityMeasure μ] (S : ShannonSimulation 2 2 n R) (hS : shannonExact μ (shannonIdentity 2) S)
    (bound : ℝ) (hb : bound ≤ b) (hNb : b+2 ≤ n) :
    (1/4 : ℝ≥0∞) ≤ shannonTail μ S (shannonMixture n) bound := by
  classical
  unfold shannonTail
  calc
    _ = ∫⁻ (_ : R), (1/4 : ℝ≥0∞) ∂μ := by simp [lintegral_const]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [shannonExactIdentityAE μ S hS] with r hr
      have hi : Function.Injective (fun x => S.encode x r) := by
        intro x y h
        simpa only [hr x, hr y] using congrArg (S.decode r) h
      let s := Finset.univ.filter (fun x : ShannonWord 2 n => b < (S.encode x r).length)
      have hc : 2^(n-1) ≤ s.card := shannonManyLongCodes hNb _ hi
      calc
        _ = (2^(n-1) : ℝ≥0∞) * (2^(n+1) : ℝ≥0∞)⁻¹ := (shannonMixtureUniformFourth n (by omega)).symm
        _ ≤ (s.card : ℝ≥0∞) * (2^(n+1) : ℝ≥0∞)⁻¹ := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) bot_le
        _ = ∑ _ ∈ s, (2^(n+1) : ℝ≥0∞)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ s, if bound < ((S.encode x r).length : ℝ) then shannonMixture n x else 0 := by
          apply Finset.sum_le_sum
          intro x hx
          have h : (b : ℝ) < ((S.encode x r).length : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx).2
          rw [if_pos (hb.trans_lt h)]
          exact shannonMixtureUniformLower n x
        _ ≤ ∑ x, if bound < ((S.encode x r).length : ℝ) then shannonMixture n x else 0 :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ s)

theorem shannonRefuteConstrainedReversePrinted : ¬shannonConstrainedReversePrinted := by
  intro h
  have hq : shannonProbability shannonBiasedBit := by
    refine ⟨?_, ?_⟩
    · intro x
      unfold shannonBiasedBit
      split <;> norm_num
    · norm_num [Fin.sum_univ_two, shannonBiasedBit]
  obtain ⟨R, meas, μ, hμ, S, hx, ht⟩ := h 2 2 (by decide) (by decide) (shannonIdentity 2)
    shannonBiasedBit hq shannonMixture shannonMixtureSameMarginals
  letI : MeasurableSpace R := meas
  letI : IsProbabilityMeasure μ := hμ
  let rate := shannonDMCInfo (shannonIdentity 2) shannonBiasedBit
  have hr : rate < 1 := shannonBiasedRateLTOne
  let epsilon := (1-rate)/2
  have he : 0 < epsilon := by dsimp [epsilon]; linarith
  have ht' := ht epsilon he
  have hlow : ∀ᶠ n : ℕ in atTop,
      (1/4 : ℝ≥0∞) ≤ shannonTail μ (S n) (shannonMixture n) ((n : ℝ) * (rate+epsilon)) := by
    obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (2 / epsilon)
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    have h' : 2 / epsilon < n := hN.trans_le (by exact_mod_cast (le_max_left N 2).trans hn)
    have h'' := (div_lt_iff₀ he).mp h'
    have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
    have hRate : rate + epsilon = 1-epsilon := by dsimp [epsilon]; ring
    have hBound : (n : ℝ) * (rate+epsilon) ≤ ((n-2 : ℕ) : ℝ) := by
      rw [hRate, Nat.cast_sub hn2]
      rw [mul_sub, mul_one]
      have hle : ((2 : ℕ) : ℝ) ≤ (n : ℝ)*epsilon := by exact_mod_cast h''.le
      exact sub_le_sub_left hle _
    exact shannonMixtureTailLower μ (S n) (hx n) _ hBound (by omega)
  have hclosed : IsClosed (Set.Ici (1/4 : ℝ≥0∞)) := isClosed_Ici
  have hbad := hclosed.mem_of_tendsto ht' hlow
  norm_num at hbad

def shannonTypeCount {a n : ℕ} (x : ShannonWord a n) (z : Fin a) : Fin (n+1) :=
  ⟨(Finset.univ.filter (fun i => x i = z)).card, by
    have hle := Finset.card_le_card (Finset.filter_subset (fun i => x i = z) Finset.univ)
    simpa using Nat.lt_succ_of_le hle⟩

def shannonPairWord {a b n : ℕ} (x : ShannonWord a n) (y : ShannonWord b n) : ShannonWord (a*b) n :=
  fun i => finProdFinEquiv (x i, y i)

def shannonJointTypes {a b n : ℕ} : Finset (Fin (a*b) → Fin (n+1)) :=
  Finset.univ.image (fun (pair : ShannonWord a n × ShannonWord b n) =>
    shannonTypeCount (shannonPairWord pair.1 pair.2))

def shannonTypeCountsPolynomialPrinted : Prop := ∀ a b : ℕ,
  ∃ K : ℝ, 0 < K ∧ ∃ n0 : ℕ, ∀ n ≥ n0,
    ((Finset.univ.image (shannonTypeCount (a := a) (n := n))).card : ℝ) ≤ K*((n : ℝ)+1)^a ∧
    ((shannonJointTypes (a := a) (b := b) (n := n)).card : ℝ) ≤ K*((n : ℝ)+1)^(a*b)

theorem shannonProveTypeCountsPolynomial : shannonTypeCountsPolynomialPrinted := by
  intro a b
  refine ⟨1, zero_lt_one, 0, ?_⟩
  intro n _
  constructor <;> rw [one_mul]
  · have h := Finset.card_le_univ (Finset.univ.image (shannonTypeCount (a := a) (n := n)))
    have h' : (Finset.univ.image (shannonTypeCount (a := a) (n := n))).card ≤ (n+1)^a := by simpa using h
    exact_mod_cast h'
  · have h := Finset.card_le_univ (shannonJointTypes (a := a) (b := b) (n := n))
    have h' : (shannonJointTypes (a := a) (b := b) (n := n)).card ≤ (n+1)^(a*b) := by simpa using h
    exact_mod_cast h'

def shannonInputType {a n : ℕ} (x : ShannonWord a n) : Finset (ShannonWord a n) :=
  Finset.univ.filter (fun y => shannonTypeCount y = shannonTypeCount x)

noncomputable def shannonUniformType {a n : ℕ} (x : ShannonWord a n) (y : ShannonWord a n) : ℝ :=
  if y ∈ shannonInputType x then ((shannonInputType x).card : ℝ)⁻¹ else 0

noncomputable def shannonWordIndex (a n : ℕ) : ShannonWord a n ≃ Fin (a^n) :=
  (Fintype.equivFin (ShannonWord a n)).trans (finCongr (by simp [ShannonWord]))

noncomputable def shannonBlockChannel {a b : ℕ} (N : ShannonDMC a b) (n : ℕ) : ShannonDMC (a^n) (b^n) where
  entry x y := shannonDMCTensor N ((shannonWordIndex a n).symm x) ((shannonWordIndex b n).symm y)
  nonnegative x y := by unfold shannonDMCTensor; exact Finset.prod_nonneg (fun i _ => N.nonnegative _ _)
  row_sum x := by
    let x₀ : ShannonWord a n := (shannonWordIndex a n).symm x
    have hs : (∑ y : ShannonWord b n, ∏ i, N.entry (x₀ i) (y i)) = 1 := by
      simp_rw [← Fintype.prod_sum]
      simp [N.row_sum]
    exact (Fintype.sum_equiv (shannonWordIndex b n).symm _ _ (fun _ => rfl)).trans hs

noncomputable def shannonTypeRate {a b n : ℕ} (N : ShannonDMC a b) (x : ShannonWord a n) : ℝ :=
  shannonDMCInfo (shannonBlockChannel N n) (fun y =>
    shannonUniformType x ((shannonWordIndex a n).symm y)) / n

def shannonStrictTypeRatePrinted : Prop := ∀ a b : ℕ, 0 < a → 0 < b → ∀ (N : ShannonDMC a b),
  ∀ n : ℕ, 0 < n → ∀ x : ShannonWord a n, shannonTypeRate N x < shannonDMCCapacity N

theorem shannonOneOutputInfo (a : ℕ) (N : ShannonDMC a 1) (p : Fin a → ℝ) (hp : ∑ x, p x = 1) :
    shannonDMCInfo N p = 0 := by
  have hRow (x : Fin a) : N.entry x 0 = 1 := by simpa [Fin.sum_univ_one] using N.row_sum x
  unfold shannonDMCInfo shannonEntropy
  simp [Fin.sum_univ_one, hRow, hp, Real.negMulLog]

theorem shannonRefuteStrictTypeRate : ¬shannonStrictTypeRatePrinted := by
  intro h
  let N : ShannonDMC 1 1 := shannonIdentity 1
  let x : ShannonWord 1 1 := fun _ => 0
  have hp : (∑ y : Fin (1^1), shannonUniformType x ((shannonWordIndex 1 1).symm y)) = 1 := by
    classical
    change (∑ y : Fin 1, shannonUniformType x ((shannonWordIndex 1 1).symm y)) = 1
    have hc : shannonInputType x = Finset.univ := by ext y; simp [shannonInputType, Subsingleton.elim y x]
    simp only [shannonUniformType, hc, Finset.mem_univ, ite_true, Finset.card_univ]
    simp [ShannonWord]
  have hz : shannonTypeRate N x = 0 := by
    unfold shannonTypeRate
    rw [shannonOneOutputInfo _ _ _ hp, zero_div]
  have hC : shannonDMCCapacity N = 0 := by
    have hv : {v : ℝ | ∃ p, shannonProbability p ∧ v = shannonDMCInfo N p} = {0} := by
      ext v
      constructor
      · rintro ⟨p,hp,rfl⟩
        simpa using shannonOneOutputInfo _ N p hp.2
      · intro hv
        have hv' : v = 0 := hv
        subst v
        refine ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp⟩, ?_⟩
        rw [shannonOneOutputInfo _ _ _ (by simp)]
    rw [shannonDMCCapacity, hv, csSup_singleton]
  have hbad := h 1 1 (by decide) (by decide) N 1 (by decide) x
  rw [hz, hC] at hbad
  exact (lt_irrefl _ hbad)

def shannonJointTypeTransitionPrinted : Prop :=
  ∀ (a b n : ℕ) (N : ShannonDMC a b) (x x' : ShannonWord a n) (y y' : ShannonWord b n),
    (∃ e : Equiv.Perm (Fin n), x' = x ∘ e ∧ y' = y ∘ e) →
    shannonDMCTensor N x' y' = shannonDMCTensor N x y

theorem shannonProveJointTypeTransition : shannonJointTypeTransitionPrinted := by
  intro a b n N x x' y y' h
  obtain ⟨e,rfl,rfl⟩ := h
  unfold shannonDMCTensor
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

structure ShannonReverseThrough (a b c d n m : ℕ) (R : Type) [MeasurableSpace R] where
  encode : ShannonWord c m → R → ShannonWord a n
  decode : ShannonWord b n → R → ShannonWord d m
  encode_measurable : ∀ x, Measurable (encode x)
  decode_measurable : ∀ z, Measurable (decode z)

noncomputable def shannonViaKernel {a b c d n m : ℕ} {R : Type} [MeasurableSpace R]
    (μ : Measure R) (N : ShannonDMC a b) (P : ShannonReverseThrough a b c d n m R)
    (x : ShannonWord c m) (y : ShannonWord d m) : ℝ≥0∞ :=
  ∫⁻ r, ∑ z, if P.decode z r = y then ENNReal.ofReal (shannonDMCTensor N (P.encode x r) z) else 0 ∂μ

noncomputable def shannonClassicalFidelity {d m : ℕ} (p q : ShannonWord d m → ℝ) : ℝ :=
  (∑ y, Real.sqrt (p y * q y))^2

noncomputable def shannonPrintedClassicalFidelity {d m : ℕ}
    (p q : ShannonWord d m → ℝ) : ℝ :=
  (∑ y, p y * q y)^2

def shannonEqFourAchievable {a b c d : ℕ} (N : ShannonDMC a b) (M : ShannonDMC c d)
    (fidelity : (m : ℕ) → (ShannonWord d m → ℝ) → (ShannonWord d m → ℝ) → ℝ)
    (epsilon : ℝ) (n m : ℕ) : Prop :=
  ∃ (R : Type) (meas : MeasurableSpace R), letI := meas
  ∃ μ : Measure R, IsProbabilityMeasure μ ∧
  ∃ protocol : ShannonReverseThrough a b c d n m R,
    ∀ x : ShannonWord c m,
      1 - epsilon < fidelity m (shannonDMCTensor M x)
        (fun y => (shannonViaKernel μ N protocol x y).toReal)

def shannonCanSimulateAtUnitRate {a b c d : ℕ} (N : ShannonDMC a b) (M : ShannonDMC c d)
    (fidelity : (m : ℕ) → (ShannonWord d m → ℝ) → (ShannonWord d m → ℝ) → ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon →
    ∀ rate : ℝ, rate < 1 →
      ∀ cutoff : ℕ, ∃ n : ℕ, cutoff ≤ n ∧ 0 < n ∧
        ∃ m : ℕ, rate < (m : ℝ) / (n : ℝ) ∧ shannonEqFourAchievable N M fidelity epsilon n m

def shannonEqualCapacityCorollaryPrinted : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → ∀ (N : ShannonDMC a b) (M : ShannonDMC c d),
    shannonDMCCapacity N = shannonDMCCapacity M →
    shannonCanSimulateAtUnitRate N M (fun _ => shannonPrintedClassicalFidelity) ∧
    shannonCanSimulateAtUnitRate M N (fun _ => shannonPrintedClassicalFidelity)

def shannonEqualCapacityCorollaryConventional : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → ∀ (N : ShannonDMC a b) (M : ShannonDMC c d),
    shannonDMCCapacity N = shannonDMCCapacity M →
    shannonCanSimulateAtUnitRate N M (fun _ => shannonClassicalFidelity) ∧
    shannonCanSimulateAtUnitRate M N (fun _ => shannonClassicalFidelity)

open scoped BigOperators Topology
open Filter

def bsFrequencyCount {d n : ℕ} (x : Fin n → Fin d) (a : Fin d) : ℕ :=
  ∑ i, if x i=a then 1 else 0

noncomputable def bsFrequencyWindow {d : ℕ} (p : Fin d → ℝ) (n : ℕ) (width : ℝ) :
    Finset (Fin n → Fin d) :=
  Finset.univ.filter fun w => ∀ a, |(bsFrequencyCount w a:ℝ)-p a*(n:ℝ)|<width*(n:ℝ)

noncomputable def bsUniformBinaryDimension (n : ℕ) (width : ℝ) : ℕ :=
  (bsFrequencyWindow (fun _ : Fin 2 => (1/2:ℝ)) n width).card

def bsBinaryOpposite (a : Fin 2) : Fin 2 := if a=0 then 1 else 0

def bsBalancedPairWord {k : ℕ} (x : Fin k → Fin 2) : Fin (k+k) → Fin 2 :=
  Sum.elim x (bsBinaryOpposite ∘ x) ∘ finSumFinEquiv.symm

lemma bsBalancedPairFrequency {k : ℕ} (x : Fin k → Fin 2) (a : Fin 2) :
    bsFrequencyCount (bsBalancedPairWord x) a=k := by
  unfold bsFrequencyCount
  calc
    _ = ∑ i : Fin k ⊕ Fin k, if Sum.elim x (bsBinaryOpposite ∘ x) i=a then (1:ℕ) else 0 := by
      apply Fintype.sum_equiv finSumFinEquiv.symm
      intro i
      rfl
    _ = ∑ i : Fin k, ((if x i=a then (1:ℕ) else 0) +
        (if bsBinaryOpposite (x i)=a then 1 else 0)) := by
      simp only [Fintype.sum_sum_type,Finset.sum_add_distrib,Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
      rfl
    _ = k := by
      have he (b : Fin 2) : (if b=a then (1:ℕ) else 0) + (if bsBinaryOpposite b=a then 1 else 0) = 1 := by
        fin_cases a <;> fin_cases b <;> decide
      simp [he]

theorem bsBinaryTypicalCardLower (k : ℕ) (hk : 0<k) (width : ℝ) (hw : 0<width) :
    2^k≤bsUniformBinaryDimension (k+k) width := by
  let mapWord (x : Fin k → Fin 2) :
      {w // w∈bsFrequencyWindow (fun _ : Fin 2 => (1/2:ℝ)) (k+k) width} := by
    refine ⟨bsBalancedPairWord x,?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun a => ?_⟩
    rw [bsBalancedPairFrequency]
    have hk' : (0:ℝ)<k := by exact_mod_cast hk
    have hDiff : (k:ℝ)-(1/2:ℝ)*((k+k:ℕ):ℝ)=0 := by
      push_cast
      ring
    rw [hDiff,abs_zero]
    exact mul_pos hw (by positivity)
  have hInj : Function.Injective mapWord := by
    intro x y hxy
    funext i
    have hval := congrArg (fun w => w.val (finSumFinEquiv (.inl i))) hxy
    simpa [mapWord,bsBalancedPairWord] using hval
  simpa [bsUniformBinaryDimension,Fintype.card_fun] using Fintype.card_le_of_injective mapWord hInj

lemma bsFourTimesNatLeTwoPow (k : ℕ) (hk : 4≤k) : 4*k≤2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k=3
    · subst k
      decide
    · have h4 : 4≤k := by omega
      have h := ih h4
      rw [pow_succ]
      omega

theorem bsRefutePrintedBinaryDimensionLimit (width : ℕ → ℝ) (hw : ∀ n, 0<n → 0<width n) :
    ¬Tendsto (fun n : ℕ => (bsUniformBinaryDimension n (width n):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
  intro hlim
  have he : ∀ᶠ n : ℕ in atTop, (bsUniformBinaryDimension n (width n):ℝ)/(n:ℝ)<2 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (1:ℝ)<2))
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  let k := max 4 N
  have hk4 : 4≤k := le_max_left 4 N
  have hk0 : 0<k := by omega
  have hNk : N≤k := le_max_right 4 N
  have hUpper := hN (k+k) (by omega)
  have hNat := (bsFourTimesNatLeTwoPow k hk4).trans
    (bsBinaryTypicalCardLower k hk0 (width (k+k)) (hw (k+k) (by omega)))
  have hReal : 4*(k:ℝ)≤(bsUniformBinaryDimension (k+k) (width (k+k)):ℝ) := by exact_mod_cast hNat
  have hden : (0:ℝ)<((k+k:ℕ):ℝ) := by exact_mod_cast (show 0<k+k by omega)
  have hLower : (2:ℝ)≤(bsUniformBinaryDimension (k+k) (width (k+k)):ℝ)/((k+k:ℕ):ℝ) := by
    apply (le_div_iff₀ hden).mpr
    push_cast
    linarith
  exact (not_lt_of_ge hLower) hUpper

open Matrix
open scoped ComplexOrder

structure BsChannel (d out : ℕ) where
  count : ℕ
  operators : Fin count → Matrix (Fin out) (Fin d) ℂ
  complete : ∑ j, (operators j)ᴴ * operators j = 1

def bsKrausApply {d out : ℕ} (N : BsChannel d out) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin out) (Fin out) ℂ :=
  ∑ j, N.operators j * ρ * (N.operators j)ᴴ

def bsTensorKrausOperator {d out : ℕ} (N : BsChannel d out) (n : ℕ)
    (choice : Fin n → Fin N.count) : Matrix (Fin n → Fin out) (Fin n → Fin d) ℂ :=
  fun x y => ∏ i, N.operators (choice i) (x i) (y i)

def bsKrausApplyPower {d out : ℕ} (N : BsChannel d out) (n : ℕ)
    (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) : Matrix (Fin n → Fin out) (Fin n → Fin out) ℂ :=
  ∑ k : Fin n → Fin N.count, bsTensorKrausOperator N n k * ρ * (bsTensorKrausOperator N n k)ᴴ

def bsIdentityChannel (d : ℕ) : BsChannel d d where
  count := 1
  operators := fun _ => 1
  complete := by simp [Fin.sum_univ_one]

def bsDensity {I : Type} [Fintype I] (ρ : Matrix I I ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace=1

def bsProbability {d : ℕ} (p : Fin d → ℝ) : Prop := (∀ i, 0≤p i) ∧ ∑ i, p i=1

noncomputable def bsLogTwo (x : ℝ) : ℝ := Real.log x / Real.log 2

noncomputable def bsDiscreteEntropy {I : Type} [Fintype I] (p : I → ℝ) : ℝ :=
  -(∑ i, p i*bsLogTwo (p i))

noncomputable def bsVonNeumannEntropy {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) : ℝ :=
  if h : A.IsHermitian then bsDiscreteEntropy h.eigenvalues else 0

def bsDiagonalDensity {d : ℕ} (p : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun i => (p i:ℂ)

noncomputable def bsSupportedFrequencyWindow {d : ℕ} (p : Fin d → ℝ) (n : ℕ) (width : ℝ) :
    Finset (Fin n → Fin d) :=
  Finset.univ.filter fun w => ∀ a, if p a=0 then bsFrequencyCount w a=0
    else |(bsFrequencyCount w a:ℝ)-p a*(n:ℝ)|<width*(n:ℝ)

noncomputable def bsNormalizedFrequencyProjector {d : ℕ}
    (p : Fin d → ℝ) (n : ℕ) (width : ℝ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  let W := bsSupportedFrequencyWindow p n width
  Matrix.diagonal fun w => if w∈W then (W.card:ℂ)⁻¹ else 0

def bsPositiveWidths (width : ℕ → ℝ) : Prop := ∀ n, 0<n → 0<width n

def bsEventuallyNonemptyWindows {d : ℕ} (p : Fin d → ℝ) (width : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, (bsSupportedFrequencyWindow p n (width n)).Nonempty

def bsOutputEntropyLimit {d out : ℕ} (N : BsChannel d out) (p : Fin d → ℝ) (width : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => bsVonNeumannEntropy
    (bsKrausApplyPower N n (bsNormalizedFrequencyProjector p n (width n)))/(n:ℝ)) atTop
      (𝓝 (bsVonNeumannEntropy (bsKrausApply N (bsDiagonalDensity p))))

def bsPrintedFirstLemma1 : Prop :=
  ∀ (d out : ℕ) (p : Fin d → ℝ) (N : BsChannel d out), bsProbability p →
    ∃ width : ℕ → ℝ, bsPositiveWidths width ∧ bsEventuallyNonemptyWindows p width ∧
      bsOutputEntropyLimit N p width

def bsPrintedRestatedLemma1 : Prop :=
  ∀ (d out env : ℕ) (p : Fin d → ℝ) (N : BsChannel d out) (E : BsChannel d env), bsProbability p →
    ∃ width : ℕ → ℝ, bsPositiveWidths width ∧ bsEventuallyNonemptyWindows p width ∧
      Tendsto (fun n : ℕ => ((bsSupportedFrequencyWindow p n (width n)).card:ℝ)/(n:ℝ)) atTop
        (𝓝 (bsDiscreteEntropy p)) ∧
      bsOutputEntropyLimit N p width ∧ bsOutputEntropyLimit E p width

lemma bsUniformBinaryEntropy : bsDiscreteEntropy (fun _ : Fin 2 => (1/2:ℝ))=1 := by
  have hLog : Real.log 2≠0 := (Real.log_pos (by norm_num)).ne'
  have hHalf : bsLogTwo (1/2:ℝ) = -1 := by
    unfold bsLogTwo
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub,neg_div,div_self hLog]
  simp only [bsDiscreteEntropy,Fin.sum_univ_two,hHalf]
  norm_num

theorem bsRefutePrintedRestatedLemma1 : ¬bsPrintedRestatedLemma1 := by
  intro h
  let p : Fin 2 → ℝ := fun _ => 1/2
  have hp : bsProbability p := by norm_num [bsProbability,p,Fin.sum_univ_two]
  obtain ⟨width,hWidth,_,hDimension,_,_⟩ := h 2 2 2 p (bsIdentityChannel 2) (bsIdentityChannel 2) hp
  have hEq (n : ℕ) : bsSupportedFrequencyWindow p n (width n) =
      bsFrequencyWindow p n (width n) := by
    ext w
    simp [bsSupportedFrequencyWindow,bsFrequencyWindow,p]
  have hEntropy : bsDiscreteEntropy p=1 := bsUniformBinaryEntropy
  simp_rw [hEq,hEntropy] at hDimension
  exact bsRefutePrintedBinaryDimensionLimit width hWidth hDimension

def bsKronecker {I J K L : Type} (A : Matrix I J ℂ) (B : Matrix K L ℂ) :
    Matrix (I × K) (J × L) ℂ := fun i j => A i.1 j.1 * B i.2 j.2

def bsApplyLeft {d out : ℕ} (N : BsChannel d out) (r : ℕ)
    (ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    Matrix (Fin out × Fin r) (Fin out × Fin r) ℂ :=
  ∑ j, bsKronecker (N.operators j) (1 : Matrix (Fin r) (Fin r) ℂ) * ρ *
    (bsKronecker (N.operators j) (1 : Matrix (Fin r) (Fin r) ℂ))ᴴ

def bsWeylShift (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => if a.val=(b.val+d-1)%d then 1 else 0

noncomputable def bsWeylPhase (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => if a=b then Complex.exp ((2:ℂ)*Real.pi*Complex.I*(a.val:ℂ)/(d:ℂ)) else 0

noncomputable def bsWeyl (d : ℕ) (j k : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  bsWeylShift d^(j.val+1)*bsWeylPhase d^(k.val+1)

noncomputable def bsMaxEntDensity (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun a b => if a.1=a.2 ∧ b.1=b.2 then (d:ℂ)⁻¹ else 0

noncomputable def bsMaxMixedDensity (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun _ => (d:ℂ)⁻¹

noncomputable def bsWeylEncodedState (d : ℕ) (j k : Fin d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  let M := bsKronecker (bsWeyl d j k) (1:Matrix (Fin d) (Fin d) ℂ)
  M*bsMaxEntDensity d*Mᴴ

def bsPrintedTwirlingEquation13 : Prop :=
  ∀ (d out : ℕ) (N : BsChannel d out), 0<d →
    (∑ j : Fin d, ∑ k : Fin d, bsApplyLeft N d (bsWeylEncodedState d j k)) =
      bsKronecker (bsKrausApply N (bsMaxMixedDensity d)) (bsMaxMixedDensity d)

lemma bsKroneckerIdentity (d r : ℕ) :
    bsKronecker (1 : Matrix (Fin d) (Fin d) ℂ) (1 : Matrix (Fin r) (Fin r) ℂ) = 1 := by
  ext a b
  by_cases h₁ : a.1=b.1 <;> by_cases h₂ : a.2=b.2 <;>
    simp [bsKronecker,Matrix.one_apply,Prod.ext_iff,h₁,h₂,Ne.symm]

lemma bsApplyIdLeft (d r : ℕ) (ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    bsApplyLeft (bsIdentityChannel d) r ρ=ρ := by
  change (∑ _j : Fin 1, bsKronecker (1 : Matrix (Fin d) (Fin d) ℂ) (1 : Matrix (Fin r) (Fin r) ℂ) *
    ρ * (bsKronecker (1 : Matrix (Fin d) (Fin d) ℂ) (1 : Matrix (Fin r) (Fin r) ℂ))ᴴ)=ρ
  rw [Fin.sum_univ_one,bsKroneckerIdentity]
  simp

lemma bsApplyIdentity (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) : bsKrausApply (bsIdentityChannel d) ρ=ρ := by
  change (∑ _j : Fin 1, 1*ρ*(1 : Matrix (Fin d) (Fin d) ℂ)ᴴ)=ρ
  rw [Fin.sum_univ_one]
  simp

lemma bsWeylShiftTwo : bsWeylShift 2=!![(0:ℂ),1;1,0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [bsWeylShift]

lemma bsWeylPhaseTwo : bsWeylPhase 2=!![(1:ℂ),0;0,-1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [bsWeylPhase]
  have h : (2:ℂ)*Real.pi*Complex.I/2=(Real.pi:ℂ)*Complex.I := by ring
  rw [h,Complex.exp_pi_mul_I]

lemma bsSquareWeylShiftTwo : bsWeylShift 2^2=1 := by
  rw [bsWeylShiftTwo,pow_two]
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

lemma bsSquareWeylPhaseTwo : bsWeylPhase 2^2=1 := by
  rw [bsWeylPhaseTwo,pow_two]
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

lemma bsEncodedBellEntry (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (bsKronecker U (1 : Matrix (Fin 2) (Fin 2) ℂ) * bsMaxEntDensity 2 *
      (bsKronecker U (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ) (0,0) (0,0) =
    U 0 0*(1/2:ℂ)*star (U 0 0) := by
  norm_num [bsKronecker,bsMaxEntDensity,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma bsWeylEntryTwo (j k : Fin 2) : bsWeyl 2 j k 0 0 = if j=0 then 0 else 1 := by
  fin_cases j <;> fin_cases k
  · change (bsWeylShift 2^1*bsWeylPhase 2^1) 0 0=0
    norm_num [bsWeylShiftTwo,bsWeylPhaseTwo,Matrix.mul_apply,Fin.sum_univ_two]
  · change (bsWeylShift 2^1*bsWeylPhase 2^2) 0 0=0
    rw [pow_one,bsSquareWeylPhaseTwo,mul_one,bsWeylShiftTwo]
    rfl
  · change (bsWeylShift 2^2*bsWeylPhase 2^1) 0 0=1
    rw [pow_one,bsSquareWeylShiftTwo,one_mul,bsWeylPhaseTwo]
    rfl
  · change (bsWeylShift 2^2*bsWeylPhase 2^2) 0 0=1
    rw [bsSquareWeylShiftTwo,bsSquareWeylPhaseTwo,one_mul]
    simp

lemma bsWeylEncodedStateEntry (j k : Fin 2) :
    bsWeylEncodedState 2 j k (0,0) (0,0) = if j=0 then 0 else (1/2:ℂ) := by
  rw [bsWeylEncodedState,bsEncodedBellEntry,bsWeylEntryTwo]
  split_ifs <;> norm_num

theorem bsRefutePrintedTwirlingEquation13 : ¬bsPrintedTwirlingEquation13 := by
  intro h
  have hBad := congrArg (fun ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => ρ (0,0) (0,0))
    (h 2 2 (bsIdentityChannel 2) (by decide))
  simp only [Matrix.sum_apply,bsApplyIdLeft,bsApplyIdentity,bsWeylEncodedStateEntry] at hBad
  norm_num [Fin.sum_univ_two,bsKronecker,bsMaxMixedDensity,Matrix.diagonal_apply] at hBad
def bsPartialTraceRight {I J : Type} [Fintype J]
    (ρ : Matrix (I × J) (I × J) ℂ) : Matrix I I ℂ := fun i j => ∑ k, ρ (i,k) (j,k)

def bsPureDensity {I : Type} (v : I → ℂ) : Matrix I I ℂ :=
  fun i j => v i*star (v j)

def bsPurifies {d r : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d × Fin r → ℂ) : Prop :=
  (∑ i, ψ i*star (ψ i))=1 ∧ bsPartialTraceRight (bsPureDensity ψ)=ρ

noncomputable def bsQuantumInformationValue {d out r : ℕ} (N : BsChannel d out)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d × Fin r → ℂ) : ℝ :=
  bsVonNeumannEntropy ρ + bsVonNeumannEntropy (bsKrausApply N ρ) -
    bsVonNeumannEntropy (bsApplyLeft N r (bsPureDensity ψ))

def bsInformationValues {d out : ℕ} (N : BsChannel d out) : Set ℝ :=
  {q | ∃ (ρ : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) (ψ : Fin d × Fin r → ℂ),
    bsDensity ρ ∧ bsPurifies ρ ψ ∧ q=bsQuantumInformationValue N ρ ψ}

def bsDiscardInputAncilla (d r : ℕ) (ρ : Matrix (Fin (d*r)) (Fin (d*r)) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ∑ k : Fin r, ρ (finProdFinEquiv (i,k)) (finProdFinEquiv (j,k))

def bsPrintedLemma2 : Prop :=
  ∀ (d out a : ℕ) (N : BsChannel d out) (N' : BsChannel (d*a) out),
    0<d → 0<out → 0<a → a≤d^2 →
    (∀ ρ : Matrix (Fin (d*a)) (Fin (d*a)) ℂ, bsKrausApply N' ρ=bsKrausApply N (bsDiscardInputAncilla d a ρ)) →
    ∃ C C' : ℝ, IsGreatest (bsInformationValues N) C ∧ IsGreatest (bsInformationValues N') C' ∧ C'≤C

noncomputable def bsEntropyDifference {d out r : ℕ} (N : BsChannel d out)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d × Fin r → ℂ) : ℝ :=
  bsVonNeumannEntropy ρ - bsVonNeumannEntropy (bsApplyLeft N r (bsPureDensity ψ))

def bsPrintedLemma3 : Prop :=
  ∀ (d out r r₀ r₁ : ℕ) (N : BsChannel d out)
    (ρ₀ ρ₁ : Matrix (Fin d) (Fin d) ℂ) (a b : ℝ),
    bsDensity ρ₀ → bsDensity ρ₁ → 0≤a → 0≤b → a+b=1 →
    ∀ (ψ : Fin d × Fin r → ℂ) (ψ₀ : Fin d × Fin r₀ → ℂ) (ψ₁ : Fin d × Fin r₁ → ℂ),
      bsPurifies ((a:ℂ) • ρ₀+(b:ℂ) • ρ₁) ψ → bsPurifies ρ₀ ψ₀ → bsPurifies ρ₁ ψ₁ →
      a*bsEntropyDifference N ρ₀ ψ₀+b*bsEntropyDifference N ρ₁ ψ₁ ≤
        bsEntropyDifference N ((a:ℂ) • ρ₀+(b:ℂ) • ρ₁) ψ

structure BsFiniteEncoder (I O : Type) [Fintype O] [DecidableEq I] where
  count : ℕ
  operators : Fin count → Matrix O I ℂ
  complete : ∑ j, (operators j)ᴴ * operators j = 1

def bsAliceKrausOnEPR {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] (r : ℕ)
    (A : BsFiniteEncoder I O) (ρ : Matrix (I × Fin r) (I × Fin r) ℂ) :
    Matrix (O × Fin r) (O × Fin r) ℂ :=
  ∑ j, bsKronecker (A.operators j) (1 : Matrix (Fin r) (Fin r) ℂ) * ρ *
    (bsKronecker (A.operators j) (1 : Matrix (Fin r) (Fin r) ℂ))ᴴ

def bsBlockNOnBobsResource {d out : ℕ} (N : BsChannel d out) (n r : ℕ)
    (ρ : Matrix ((Fin n → Fin d) × Fin r) ((Fin n → Fin d) × Fin r) ℂ) :
    Matrix ((Fin n → Fin out) × Fin r) ((Fin n → Fin out) × Fin r) ℂ :=
  ∑ j : Fin n → Fin N.count,
    bsKronecker (bsTensorKrausOperator N n j) (1 : Matrix (Fin r) (Fin r) ℂ) * ρ *
    (bsKronecker (bsTensorKrausOperator N n j) (1 : Matrix (Fin r) (Fin r) ℂ))ᴴ

def bsEPRCode {d out : ℕ} (N : BsChannel d out) (n m : ℕ) (ε : ℝ) : Prop :=
  ∃ e : ℕ,
    ∃ (encode : Fin (2^m) → BsFiniteEncoder (Fin (2^e)) (Fin n → Fin d))
      (decode : Fin (2^m) → Matrix ((Fin n → Fin out) × Fin (2^e)) ((Fin n → Fin out) × Fin (2^e)) ℂ),
      (∀ s, (decode s).PosSemidef) ∧ (∑ s, decode s)=1 ∧
      ∀ s, 1-ε < ((decode s * bsBlockNOnBobsResource N n (2^e)
        (bsAliceKrausOnEPR (2^e) (encode s) (bsMaxEntDensity (2^e)))).trace).re

def bsOperationalEARates {d out : ℕ} (N : BsChannel d out) : Set ℝ :=
  {q | 0≤q ∧ ∀ (ε η : ℝ), 0<ε → 0<η → ∀ L : ℕ,
    ∃ n m : ℕ, L≤n ∧ 0<n ∧ bsEPRCode N n m ε ∧ q-η<(m:ℝ)/(n:ℝ)}

def bsPrintedTheorem1 : Prop :=
  ∀ (d out : ℕ) (N : BsChannel d out), 0<d → 0<out →
    IsGreatest (bsInformationValues N) (sSup (bsOperationalEARates N))
noncomputable def bsDampingKrausOne (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1,0;0,((Real.sqrt (1-p):ℝ):ℂ)]

noncomputable def bsDampingKrausTwo (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0,((Real.sqrt p:ℝ):ℂ);0,0]

lemma bsSquareRootCoercion (s : ℝ) (hs : 0≤s) :
    ((Real.sqrt s:ℝ):ℂ)*((Real.sqrt s:ℝ):ℂ)=(s:ℂ) := by
  exact_mod_cast Real.mul_self_sqrt hs

theorem bsDampingPrintedKrausComplete (p : ℝ) (hp : 0≤p) (hp1 : p≤1) :
    (bsDampingKrausOne p)ᴴ * bsDampingKrausOne p +
      (bsDampingKrausTwo p)ᴴ * bsDampingKrausTwo p = 1 := by
  have h1 := bsSquareRootCoercion p hp
  have h2 := bsSquareRootCoercion (1-p) (sub_nonneg.mpr hp1)
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [bsDampingKrausOne,bsDampingKrausTwo,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,Fin.sum_univ_two,h1,h2]

noncomputable def bsAmplitudeDamping (p : ℝ) (hp : 0≤p) (hp1 : p≤1) : BsChannel 2 2 where
  count := 2
  operators := ![bsDampingKrausOne p,bsDampingKrausTwo p]
  complete := by
    rw [Fin.sum_univ_two]
    exact bsDampingPrintedKrausComplete p hp hp1

noncomputable def bsDampingBinaryDensity (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1-(x:ℂ),0;0,(x:ℂ)]

noncomputable def bsDampingPlusMinusDensity (x : ℝ) (positive : Bool) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let s : ℂ := (if positive then 1 else -1)*((Real.sqrt (x*(1-x)):ℝ):ℂ)
  !![1-(x:ℂ),s;s,(x:ℂ)]

theorem bsDampingPrintedPureSignals (x : ℝ) (hx : 0≤x) (hx1 : x≤1) (positive : Bool) :
    ∃ ψ : Fin 2 → ℂ, (∑ i, ψ i*star (ψ i))=1 ∧
      bsDampingPlusMinusDensity x positive=bsPureDensity ψ := by
  let a : ℂ := (Real.sqrt (1-x):ℝ)
  let b : ℂ := (Real.sqrt x:ℝ)
  let s : ℂ := if positive then 1 else -1
  have he : ((Real.sqrt (x*(1-x)):ℝ):ℂ)=b*a := by
    rw [Real.sqrt_mul hx]
    push_cast
    rfl
  have haa : a*a=1-(x:ℂ) := by
    simpa [a] using bsSquareRootCoercion (1-x) (sub_nonneg.mpr hx1)
  have hbb : b*b=(x:ℂ) := bsSquareRootCoercion x hx
  have hsa : star a = a := by simp [a]
  have hsb : star b = b := by simp [b]
  refine ⟨![a,s*b],?_,?_⟩
  · rw [Fin.sum_univ_two]
    cases positive <;> simp [s,hsa,hsb,haa,hbb]
  · ext i j
    fin_cases i <;> fin_cases j <;> cases positive <;>
      simp [bsDampingPlusMinusDensity,bsPureDensity,s,he,hsa,hsb,haa,hbb,mul_comm]

noncomputable def bsComplementMatrix {d out : ℕ} (N : BsChannel d out)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin N.count) (Fin N.count) ℂ :=
  fun a b => (N.operators a * ρ * (N.operators b)ᴴ).trace

noncomputable def bsBinaryEntropy (x : ℝ) : ℝ := bsDiscreteEntropy (![1-x,x] : Fin 2 → ℝ)

noncomputable def bsDampingEAObjective (p x : ℝ) : ℝ :=
  bsBinaryEntropy x + bsBinaryEntropy ((1-p)*x) - bsBinaryEntropy (p*x)

noncomputable def bsDampingHolevoObjective (p x : ℝ) : ℝ :=
  bsBinaryEntropy ((1-p)*x) - bsBinaryEntropy ((1-Real.sqrt (1-4*p*(1-p)*x^2))/2)

def bsDampingEAValues (p : ℝ) : Set ℝ :=
  {q | ∃ x∈Set.Icc (0:ℝ) 1, q=bsDampingEAObjective p x}

def bsDampingHolevoValues (p : ℝ) : Set ℝ :=
  {q | ∃ x∈Set.Icc (0:ℝ) 1, q=bsDampingHolevoObjective p x}

def bsHolevoInformationValues {d out : ℕ} (N : BsChannel d out) : Set ℝ :=
  {q | ∃ (r : ℕ) (a : Fin r → ℝ) (states : Fin r → Matrix (Fin d) (Fin d) ℂ),
    bsProbability a ∧ (∀ j, bsDensity (states j)) ∧
    q=bsVonNeumannEntropy (bsKrausApply N (∑ j, (a j:ℂ) • states j))-
      ∑ j, a j*bsVonNeumannEntropy (bsKrausApply N (states j))}

def bsPrintedDampingCapacityReduction : Prop :=
  ∀ (p : ℝ) (hp : 0≤p) (hp1 : p≤1),
    ∃ E H : ℝ, IsGreatest (bsInformationValues (bsAmplitudeDamping p hp hp1)) E ∧
      IsGreatest (bsHolevoInformationValues (bsAmplitudeDamping p hp hp1)) H ∧
      IsGreatest (bsDampingEAValues p) E ∧ IsGreatest (bsDampingHolevoValues p) H

def bsPrintedDampingFixedStateAsymptotics : Prop :=
  ∀ x : ℝ, 0<x → x<1 →
    Tendsto (fun p => bsDampingEAObjective p x/(-x*(1-p)*bsLogTwo (1-p))) (𝓝[<] (1:ℝ)) (𝓝 1) ∧
    Tendsto (fun p => bsDampingHolevoObjective p x/(-x*(1-x)*(1-p)*bsLogTwo (1-p)))
      (𝓝[<] (1:ℝ)) (𝓝 1)

def bsPrintedDampingMaximizerLimits : Prop :=
  ∀ (xE xH : ℝ → ℝ),
    (∀ p : ℝ, 0≤p → p<1 → xE p∈Set.Icc (0:ℝ) 1 ∧ xH p∈Set.Icc (0:ℝ) 1 ∧
      IsGreatest (bsDampingEAValues p) (bsDampingEAObjective p (xE p)) ∧
      IsGreatest (bsDampingHolevoValues p) (bsDampingHolevoObjective p (xH p))) →
    Tendsto xE (𝓝[<] (1:ℝ)) (𝓝 1) ∧ Tendsto xH (𝓝[<] (1:ℝ)) (𝓝 (1/2)) ∧
    Tendsto (fun p => bsDampingEAObjective p (xE p)/bsDampingHolevoObjective p (xH p))
      (𝓝[<] (1:ℝ)) (𝓝 4)

noncomputable def bsThermalPhotonWeight (S : ℝ) (j : ℕ) : ℝ :=
  (S+1)⁻¹*(S/(S+1))^j

noncomputable def bsThermalEntropyFormula (S : ℝ) : ℝ :=
  (S+1)*bsLogTwo (S+1)-S*bsLogTwo S

lemma bsThermalProbabilityHasSum (S : ℝ) (hS : 0≤S) :
    HasSum (bsThermalPhotonWeight S) 1 := by
  let r := S/(S+1)
  have hden : 0<S+1 := by linarith
  have hr0 : 0≤r := div_nonneg hS hden.le
  have hr1 : r<1 := (div_lt_one hden).mpr (by linarith)
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((S+1)⁻¹)
  have he : (S+1)⁻¹*(1-r)⁻¹=1 := by
    dsimp [r]
    field_simp
    ring
  change HasSum (fun i => (S+1)⁻¹*r^i) 1
  rw [he] at h
  exact h

lemma bsThermalMeanHasSum (S : ℝ) (hS : 0≤S) :
    HasSum (fun j : ℕ => (j:ℝ)*bsThermalPhotonWeight S j) S := by
  let r := S/(S+1)
  have hden : 0<S+1 := by linarith
  have hr0 : 0≤r := div_nonneg hS hden.le
  have hr1 : r<1 := (div_lt_one hden).mpr (by linarith)
  have hNorm : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr0] using hr1
  have h := (hasSum_descFactorial_mul_geometric_of_norm_lt_one 1 hNorm).mul_left ((S+1)⁻¹)
  convert h using 1
  · funext i
    simp [bsThermalPhotonWeight,r,mul_assoc,mul_left_comm,mul_comm,Nat.descFactorial]
  · dsimp [r]
    norm_num
    field_simp
    ring

def bsPrintedThermalStateNumberEntropy : Prop :=
  ∀ S : ℝ, 0≤S → (∀ j, 0≤bsThermalPhotonWeight S j) ∧
    HasSum (bsThermalPhotonWeight S) 1 ∧
    HasSum (fun j : ℕ => (j:ℝ)*bsThermalPhotonWeight S j) S ∧
    -(∑' j : ℕ, bsThermalPhotonWeight S j*bsLogTwo (bsThermalPhotonWeight S j))=
      bsThermalEntropyFormula S

theorem bsProvePrintedThermalStateNumberEntropy : bsPrintedThermalStateNumberEntropy := by
  intro S hS
  have hden : 0<S+1 := by linarith
  have hr0 : 0≤S/(S+1) := div_nonneg hS hden.le
  have hP := bsThermalProbabilityHasSum S hS
  have hMean := bsThermalMeanHasSum S hS
  refine ⟨fun j => mul_nonneg (inv_nonneg.mpr hden.le) (pow_nonneg hr0 j), hP,hMean,?_⟩
  by_cases hzero : S=0
  · subst S
    have hAll (j : ℕ) : bsThermalPhotonWeight 0 j*bsLogTwo (bsThermalPhotonWeight 0 j)=0 := by
      cases j <;> simp [bsThermalPhotonWeight,bsLogTwo]
    simp only [hAll,tsum_zero,neg_zero]
    simp only [bsThermalEntropyFormula,zero_add,one_mul,zero_mul,
      sub_zero,bsLogTwo,Real.log_one,zero_div]
  have hSpos : 0<S := lt_of_le_of_ne hS (Ne.symm hzero)
  let r := S/(S+1)
  have hr : 0<r := div_pos hSpos hden
  have hTerm (j : ℕ) : -(bsThermalPhotonWeight S j*bsLogTwo (bsThermalPhotonWeight S j)) =
      bsThermalPhotonWeight S j*bsLogTwo (S+1) +
        ((j:ℝ)*bsThermalPhotonWeight S j)*(-bsLogTwo r) := by
    have hl : bsLogTwo (bsThermalPhotonWeight S j) = -bsLogTwo (S+1)+(j:ℝ)*bsLogTwo r := by
      change bsLogTwo ((S+1)⁻¹*r^j)=_
      unfold bsLogTwo
      rw [Real.log_mul (inv_ne_zero hden.ne') (pow_ne_zero j hr.ne'),Real.log_inv,Real.log_pow]
      ring
    rw [hl]
    ring
  have hSplit := ((hP.mul_right (bsLogTwo (S+1))).add (hMean.mul_right (-bsLogTwo r))).tsum_eq
  rw [←tsum_neg]
  simp_rw [hTerm]
  rw [hSplit,one_mul]
  unfold bsThermalEntropyFormula bsLogTwo
  have hlog := Real.log_div hSpos.ne' hden.ne'
  dsimp [r]
  rw [hlog]
  ring

noncomputable def bsCoherentPhotonWeight (u : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-u)*(u^j/(j.factorial:ℝ))

lemma bsExponentialSeriesHasSum (u : ℝ) :
    HasSum (fun j : ℕ => u^j/(j.factorial:ℝ)) (Real.exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp u

lemma bsCoherentPhotonMean (u : ℝ) :
    HasSum (fun j : ℕ => (j:ℝ)*bsCoherentPhotonWeight u j) u := by
  have hs := bsExponentialSeriesHasSum u
  have hShift : HasSum (fun j : ℕ => ((j+1:ℕ):ℝ)*bsCoherentPhotonWeight u (j+1)) u := by
    have hExp : Real.exp (-u)*Real.exp u=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    convert (hs.mul_left (Real.exp (-u)*u)) using 1
    · funext j
      have hfact : (j.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
      have hj : (j:ℝ)+1≠0 := by positivity
      simp only [bsCoherentPhotonWeight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      field_simp <;> ring
    · rw [mul_comm (Real.exp (-u)) u,mul_assoc,hExp,mul_one]
  have h := (hasSum_nat_add_iff' (f := fun j : ℕ => (j:ℝ)*bsCoherentPhotonWeight u j) 1).mp
    (by simpa using hShift)
  simpa [bsCoherentPhotonWeight] using h
lemma bsSquareNatLeTwoPow (k : ℕ) (hk : 4≤k) : k*k≤2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=3
    · subst k
      decide
    have h4 : 4≤k := by omega
    have h4' : (4:ℤ)≤k := by exact_mod_cast h4
    have haux : (k+1)*(k+1)≤2*(k*k) := by
      have ht : 0≤((k:ℤ)-3)*((k:ℤ)+1) := mul_nonneg (by linarith) (by linarith)
      exact_mod_cast (show ((k:ℤ)+1)*((k:ℤ)+1)≤2*((k:ℤ)*k) by nlinarith)
    rw [pow_succ]
    exact haux.trans (by have hh := ih h4; omega)

theorem bsNoFinitePrintedBinaryCompressionDimensionLimit (block : ℕ) (hb : 0<block)
    (width limit : ℝ) (hw : 0<width) :
    ¬Tendsto (fun n : ℕ => (bsUniformBinaryDimension (n*block) width:ℝ)/(n:ℝ)) atTop (𝓝 limit) := by
  intro hlim
  have he : ∀ᶠ n : ℕ in atTop, (bsUniformBinaryDimension (n*block) width:ℝ)/(n:ℝ)<limit+1 :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  obtain ⟨M,hM⟩ := exists_nat_ge (2*(limit+1))
  let k := max 4 (max N M)
  have hk4 : 4≤k := le_max_left _ _
  have hk0 : 0<k := by omega
  have hNk : N≤k := (le_max_left N M).trans (le_max_right _ _)
  have hMk : M≤k := (le_max_right N M).trans (le_max_right _ _)
  have hkn : k≤k*block := by simpa using Nat.mul_le_mul_left k hb
  have hkn0 : 0<k*block := Nat.mul_pos hk0 hb
  have ht := bsBinaryTypicalCardLower (k*block) hkn0 width hw
  have hNat : k*k≤bsUniformBinaryDimension ((k+k)*block) width := by
    rw [Nat.add_mul]
    exact (bsSquareNatLeTwoPow k hk4).trans ((pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) hkn).trans ht)
  have hReal : (k:ℝ)*(k:ℝ)≤(bsUniformBinaryDimension ((k+k)*block) width:ℝ) := by exact_mod_cast hNat
  have hk' : (0:ℝ)<k := by exact_mod_cast hk0
  have hDen : (0:ℝ)<((k+k:ℕ):ℝ) := by exact_mod_cast (show 0<k+k by omega)
  have hLower : (k:ℝ)/2≤(bsUniformBinaryDimension ((k+k)*block) width:ℝ)/((k+k:ℕ):ℝ) := by
    apply (le_div_iff₀ hDen).mpr
    push_cast
    nlinarith
  have hMk' : (M:ℝ)≤k := by exact_mod_cast hMk
  have hUpper := hN (k+k) (by omega)
  linarith

def bsPrintedFiniteDimensionBoundIdentity : Prop :=
  ∀ (n : ℕ), 0<n → ∀ δ₁ δ₂ : ℝ, 0<δ₁ → 0<δ₂ →
    ∃ v : ℝ,
       bsVonNeumannEntropy (bsKrausApplyPower (bsIdentityChannel 2) n
         (bsNormalizedFrequencyProjector (fun _ : Fin 2 => (1/2:ℝ)) n δ₁)) ≤ v ∧
       Tendsto (fun m => (bsUniformBinaryDimension (m*n) δ₂:ℝ)/(m:ℝ)) atTop (𝓝 v) ∧
       v≤(n:ℝ)*1

theorem bsRefutePrintedFiniteDimensionBoundIdentity : ¬bsPrintedFiniteDimensionBoundIdentity := by
  intro h
  obtain ⟨v,_,hv,_⟩ := h 2 (by decide) 1 1 (by norm_num) (by norm_num)
  exact bsNoFinitePrintedBinaryCompressionDimensionLimit 2 (by decide) 1 v (by norm_num) hv
noncomputable def bsGaussianDOne (N S : ℝ) : ℝ := Real.sqrt ((N+1)^2+4*N*S)

noncomputable def bsUpperSqueezeFactor (N S t : ℝ) : ℝ :=
  (t^2+(4*S+2)*t+1)/(4*(N*t-1))

noncomputable def bsLowerSqueezeFactor (N S t : ℝ) : ℝ :=
  (-t^2+(4*S+2)*t-1)/(4*(N*t+1))

lemma bsGaussianDOneBounds (N S : ℝ) (hN : 0<N) (hS : 0≤S) :
    N+1≤bsGaussianDOne N S ∧ (bsGaussianDOne N S)^2=(N+1)^2+4*N*S := by
  have h : 0≤4*N*S := by positivity
  have hN1 : 0≤N+1 := by linarith
  have hmono := Real.sqrt_le_sqrt (show (N+1)^2≤(N+1)^2+4*N*S by linarith)
  refine ⟨?_,Real.sq_sqrt (by positivity)⟩
  simpa [bsGaussianDOne,Real.sqrt_sq hN1] using hmono

lemma bsUpperSqueezeCompleteSquare (N A u t : ℝ) (hN : N≠0)
    (hR : N*u^2-2*u-A-N=0) :
    t^2+A*t+1 = (2*u+A)/N*(N*t-1)+(t-u)^2 := by
  field_simp
  linear_combination -hR

lemma bsLowerSqueezeCompleteSquare (N A u t : ℝ) (hN : N≠0)
    (hR : N*u^2+2*u-A-N=0) :
    -t^2+A*t-1 = (A-2*u)/N*(N*t+1)-(t-u)^2 := by
  field_simp
  linear_combination hR

def bsPrintedTeleportationUpperOptimizer : Prop :=
  ∀ (N S : ℝ), 0<N → 0≤S →
    let u := (bsGaussianDOne N S+1)/N
    let value := bsLogTwo (1+(S+(bsGaussianDOne N S+N+1)/(2*N))/N)
    1≤u ∧ 0<N*u-1 ∧
    bsLogTwo (1+bsUpperSqueezeFactor N S u)=value ∧
    ∀ t, 1≤t → 0<N*t-1 → value≤bsLogTwo (1+bsUpperSqueezeFactor N S t)

def bsPrintedDenseCodingLowerOptimizer : Prop :=
  ∀ (N S : ℝ), 0<N → 0≤S →
    let u := (bsGaussianDOne N S-1)/N
    let value := bsLogTwo (1+(S-(bsGaussianDOne N S-N-1)/(2*N))/N)
    1≤u ∧ 0≤bsLowerSqueezeFactor N S u ∧
    bsLogTwo (1+bsLowerSqueezeFactor N S u)=value ∧
    ∀ t, 1≤t → 0≤bsLowerSqueezeFactor N S t →
      bsLogTwo (1+bsLowerSqueezeFactor N S t)≤value

lemma bsLogTwoMonoPositive {a b : ℝ} (ha : 0<a) (hab : a≤b) : bsLogTwo a≤bsLogTwo b := by
  unfold bsLogTwo
  exact div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_nonneg (by norm_num))

theorem bsProvePrintedTeleportationUpperOptimizer : bsPrintedTeleportationUpperOptimizer := by
  intro N S hN hS
  let D := bsGaussianDOne N S
  let A := 4*S+2
  let u := (D+1)/N
  let mid := (2*u+A)/(4*N)
  obtain ⟨hD,hD₂⟩ := bsGaussianDOneBounds N S hN hS
  have hDa : N+1≤D := hD
  have hDb : D^2=(N+1)^2+4*N*S := hD₂
  have hu : 1≤u := (le_div_iff₀ hN).mpr (by linarith)
  have hdu : 0<N*u-1 := by
    dsimp [u]
    have hE : N*((D+1)/N)=D+1 := by field_simp
    linarith
  have hRoot : N*u^2-2*u-A-N=0 := by
    dsimp [u,A]
    field_simp
    nlinarith
  have hEq (t : ℝ) (ht : 0<N*t-1) :
      bsUpperSqueezeFactor N S t = mid+(t-u)^2/(4*(N*t-1)) := by
    unfold bsUpperSqueezeFactor
    change (t^2+A*t+1)/(4*(N*t-1)) = _
    rw [bsUpperSqueezeCompleteSquare N A u t hN.ne' hRoot,add_div]
    congr 1
    dsimp [mid]
    field_simp
  have hMid : mid=(S+(D+N+1)/(2*N))/N := by
    dsimp [mid,u,A]
    field_simp
    ring
  have hMid0 : 0≤mid := by
    dsimp [mid,A]
    positivity
  have hVal : bsUpperSqueezeFactor N S u=mid := by rw [hEq u hdu]; simp
  change 1≤u ∧ 0<N*u-1 ∧ _
  refine ⟨hu,hdu,?_⟩
  rw [←hMid,hVal]
  refine ⟨rfl,fun t _ ht => bsLogTwoMonoPositive (by linarith) ?_⟩
  rw [hEq t ht]
  have hn : 0≤(t-u)^2/(4*(N*t-1)) := div_nonneg (sq_nonneg _) (by positivity)
  linarith

theorem bsProvePrintedDenseCodingLowerOptimizer : bsPrintedDenseCodingLowerOptimizer := by
  intro N S hN hS
  let D := bsGaussianDOne N S
  let A := 4*S+2
  let u := (D-1)/N
  let mid := (A-2*u)/(4*N)
  obtain ⟨hD,hD₂⟩ := bsGaussianDOneBounds N S hN hS
  have hDa : N+1≤D := hD
  have hDb : D^2=(N+1)^2+4*N*S := hD₂
  have hu : 1≤u := (le_div_iff₀ hN).mpr (by linarith)
  have hRoot : N*u^2+2*u-A-N=0 := by
    dsimp [u,A]
    field_simp
    nlinarith
  have hEq (t : ℝ) (ht : 1≤t) :
      bsLowerSqueezeFactor N S t = mid-(t-u)^2/(4*(N*t+1)) := by
    unfold bsLowerSqueezeFactor
    change (-t^2+A*t-1)/(4*(N*t+1)) = _
    rw [bsLowerSqueezeCompleteSquare N A u t hN.ne' hRoot,sub_div]
    congr 1
    dsimp [mid]
    have ht' : 0<N*t+1 := by positivity
    field_simp
  have hMid : mid=(S-(D-N-1)/(2*N))/N := by
    dsimp [mid,u,A]
    field_simp
    ring
  have h1 : 0≤bsLowerSqueezeFactor N S 1 := by
    have h : 0≤S/(N+1) := div_nonneg hS (by positivity)
    convert h using 1
    unfold bsLowerSqueezeFactor
    field_simp
    ring
  have hMid0 : 0≤mid := by
    rw [hEq 1 le_rfl] at h1
    exact h1.trans (sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity)))
  have hVal : bsLowerSqueezeFactor N S u=mid := by rw [hEq u hu]; simp
  change 1≤u ∧ 0≤bsLowerSqueezeFactor N S u ∧ _
  refine ⟨hu,by rwa [hVal],?_⟩
  rw [←hMid,hVal]
  refine ⟨rfl,fun t ht hP => bsLogTwoMonoPositive (by linarith) ?_⟩
  rw [hEq t ht]
  have ht' : 0<N*t+1 := by positivity
  have hn : 0≤(t-u)^2/(4*(N*t+1)) := div_nonneg (sq_nonneg _) (by positivity)
  linarith
noncomputable def bsGaussianOutputEnergy (k N S : ℝ) : ℝ :=
  if k≤1 then k^2*S+N else k^2*S+N+k^2-1

noncomputable def bsGaussianEntropyDiscriminant (k N S : ℝ) : ℝ :=
  Real.sqrt ((S+bsGaussianOutputEnergy k N S+1)^2-4*k^2*S*(S+1))

noncomputable def bsPrintedGaussianCE (k N S : ℝ) : ℝ :=
  let y := bsGaussianOutputEnergy k N S
  let D := bsGaussianEntropyDiscriminant k N S
  bsThermalEntropyFormula S+bsThermalEntropyFormula y-
    bsThermalEntropyFormula ((D+y-S-1)/2)-bsThermalEntropyFormula ((D-y+S-1)/2)

noncomputable def bsThermalNaturalLogArgument (n : ℕ) : ℝ :=
  ((n:ℝ)+1)^(n+1)/(n:ℝ)^n

lemma bsThermalNaturalLogArgumentPositive (n : ℕ) (hn : 0<n) :
    0<bsThermalNaturalLogArgument n := by
  unfold bsThermalNaturalLogArgument
  exact div_pos (by positivity) (pow_pos (by exact_mod_cast hn) _)

lemma bsThermalEntropyIntegerLog (n : ℕ) (hn : 0<n) :
    bsThermalEntropyFormula (n:ℝ)=bsLogTwo (bsThermalNaturalLogArgument n) := by
  unfold bsThermalEntropyFormula bsThermalNaturalLogArgument bsLogTwo
  have hpos : (0:ℝ)<n := by exact_mod_cast hn
  rw [Real.log_div (pow_ne_zero _ (by positivity)) (pow_ne_zero _ hpos.ne'),Real.log_pow,Real.log_pow]
  push_cast
  ring

lemma bsFourThermalCombinationLog (a b c d : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    bsThermalEntropyFormula (a:ℝ)+bsThermalEntropyFormula (b:ℝ)-bsThermalEntropyFormula (c:ℝ)-
      bsThermalEntropyFormula (d:ℝ) =
    bsLogTwo (bsThermalNaturalLogArgument a*bsThermalNaturalLogArgument b /
      (bsThermalNaturalLogArgument c*bsThermalNaturalLogArgument d)) := by
  rw [bsThermalEntropyIntegerLog a ha,bsThermalEntropyIntegerLog b hb,bsThermalEntropyIntegerLog c hc,
    bsThermalEntropyIntegerLog d hd]
  unfold bsLogTwo
  have ha' := bsThermalNaturalLogArgumentPositive a ha
  have hb' := bsThermalNaturalLogArgumentPositive b hb
  have hc' := bsThermalNaturalLogArgumentPositive c hc
  have hd' := bsThermalNaturalLogArgumentPositive d hd
  rw [Real.log_div (mul_ne_zero ha'.ne' hb'.ne') (mul_ne_zero hc'.ne' hd'.ne'),
    Real.log_mul ha'.ne' hb'.ne', Real.log_mul hc'.ne' hd'.ne']
  ring

def bsPrintedAmplifierGaussianBounds : Prop :=
  ∀ k N S : ℝ, 1≤k → k^2<N → 0≤S →
    bsLogTwo (1+k^2*S/(N+1))≤bsPrintedGaussianCE k N S ∧
      bsPrintedGaussianCE k N S≤bsLogTwo (1+(S+1)/(N/k^2-1))

def bsPrintedAttenuatorGaussianBounds : Prop :=
  ∀ k N S : ℝ, 0<k → k≤1 → 1<N → 0≤S →
    bsLogTwo (1+S/(N/k^2+1))≤bsPrintedGaussianCE k N S ∧
      bsPrintedGaussianCE k N S≤bsLogTwo (1+k^2*(S+1)/(N-1))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem bsRefutePrintedAmplifierGaussianBounds : ¬bsPrintedAmplifierGaussianBounds := by
  intro h
  have hY : bsGaussianOutputEnergy 3 14 4=58 := by norm_num [bsGaussianOutputEnergy]
  have hD : bsGaussianEntropyDiscriminant 3 14 4=57 := by
    rw [bsGaussianEntropyDiscriminant,hY]
    have hsq : ((4:ℝ)+58+1)^2-4*3^2*4*(4+1)=57^2 := by norm_num
    rw [hsq,Real.sqrt_sq (by norm_num)]
  have hCE : bsPrintedGaussianCE 3 14 4 =
      bsThermalEntropyFormula 4+bsThermalEntropyFormula 58-bsThermalEntropyFormula 55-
        bsThermalEntropyFormula 1 := by
    norm_num [bsPrintedGaussianCE,hY,hD]
  have hR : bsThermalNaturalLogArgument 4*bsThermalNaturalLogArgument 58 /
      (bsThermalNaturalLogArgument 55*bsThermalNaturalLogArgument 1)<(17/5:ℝ) := by
    norm_num [bsThermalNaturalLogArgument]
  have hP : 0 < bsThermalNaturalLogArgument 4*bsThermalNaturalLogArgument 58 /
      (bsThermalNaturalLogArgument 55*bsThermalNaturalLogArgument 1) := by
    exact div_pos (mul_pos (bsThermalNaturalLogArgumentPositive 4 (by decide))
      (bsThermalNaturalLogArgumentPositive 58 (by decide)))
      (mul_pos (bsThermalNaturalLogArgumentPositive 55 (by decide))
        (bsThermalNaturalLogArgumentPositive 1 (by decide)))
  have hCmp := div_lt_div_of_pos_right (Real.log_lt_log hP hR) (Real.log_pos (by norm_num : (1:ℝ)<2))
  have hCeLt : bsPrintedGaussianCE 3 14 4<bsLogTwo (17/5) := by
    rw [hCE]
    exact ((bsFourThermalCombinationLog 4 58 55 1 (by decide) (by decide) (by decide) (by decide))).trans_lt hCmp
  have hCeGe := (h 3 14 4 (by norm_num) (by norm_num) (by norm_num)).1
  have hInput : (1:ℝ)+3^2*4/(14+1)=17/5 := by norm_num
  rw [hInput] at hCeGe
  exact (not_lt_of_ge hCeGe) hCeLt

theorem bsRefutePrintedAttenuatorGaussianBounds : ¬bsPrintedAttenuatorGaussianBounds := by
  intro h
  have hY : bsGaussianOutputEnergy (1/2) 4 24=10 := by norm_num [bsGaussianOutputEnergy]
  have hD : bsGaussianEntropyDiscriminant (1/2) 4 24=25 := by
    rw [bsGaussianEntropyDiscriminant,hY]
    have hsq : ((24:ℝ)+10+1)^2-4*(1/2)^2*24*(24+1)=25^2 := by norm_num
    rw [hsq,Real.sqrt_sq (by norm_num)]
  have hCE : bsPrintedGaussianCE (1/2) 4 24 =
      bsThermalEntropyFormula 24+bsThermalEntropyFormula 10-bsThermalEntropyFormula 5-
        bsThermalEntropyFormula 19 := by
    norm_num [bsPrintedGaussianCE,hY,hD]
  have hR : bsThermalNaturalLogArgument 24*bsThermalNaturalLogArgument 10 /
      (bsThermalNaturalLogArgument 5*bsThermalNaturalLogArgument 19)<(41/17:ℝ) := by
    norm_num [bsThermalNaturalLogArgument]
  have hP : 0 < bsThermalNaturalLogArgument 24*bsThermalNaturalLogArgument 10 /
      (bsThermalNaturalLogArgument 5*bsThermalNaturalLogArgument 19) := by
    exact div_pos (mul_pos (bsThermalNaturalLogArgumentPositive 24 (by decide))
      (bsThermalNaturalLogArgumentPositive 10 (by decide)))
      (mul_pos (bsThermalNaturalLogArgumentPositive 5 (by decide))
        (bsThermalNaturalLogArgumentPositive 19 (by decide)))
  have hCmp := div_lt_div_of_pos_right (Real.log_lt_log hP hR) (Real.log_pos (by norm_num : (1:ℝ)<2))
  have hCeLt : bsPrintedGaussianCE (1/2) 4 24<bsLogTwo (41/17) := by
    rw [hCE]
    exact ((bsFourThermalCombinationLog 24 10 5 19 (by decide) (by decide) (by decide) (by decide))).trans_lt hCmp
  have hCeGe := (h (1/2) 4 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hInput : (1:ℝ)+24/(4/(1/2)^2+1)=41/17 := by norm_num
  rw [hInput] at hCeGe
  exact (not_lt_of_ge hCeGe) hCeLt

noncomputable def bsSqueezedNumberKets (r : ℝ) (i j : ℕ) : ℝ :=
  if i=j then (Real.tanh r)^i/Real.cosh r else 0

lemma bsSqueezingCoefficientSquare (r : ℝ) (i : ℕ) :
    ((Real.tanh r)^i/Real.cosh r)^2=bsThermalPhotonWeight ((Real.sinh r)^2) i := by
  have hcosh : (Real.cosh r)^2=(Real.sinh r)^2+1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq r]
  have ht : (Real.tanh r)^2 = (Real.sinh r)^2/((Real.sinh r)^2+1) := by
    rw [Real.tanh_eq_sinh_div_cosh,div_pow,hcosh]
  calc
    _ = (((Real.tanh r)^2)^i)/((Real.cosh r)^2) := by rw [div_pow,←pow_mul,←pow_mul,Nat.mul_comm]
    _ = _ := by rw [hcosh,ht,bsThermalPhotonWeight]; ring

def bsPrintedSqueezedThermalMarginals : Prop :=
  ∀ r : ℝ, 0≤r →
    ((∀ i k : ℕ, (∑' j, bsSqueezedNumberKets r i j * bsSqueezedNumberKets r k j) =
      if i=k then bsThermalPhotonWeight ((Real.sinh r)^2) i else 0) ∧
    (∀ j k : ℕ, (∑' i, bsSqueezedNumberKets r i j * bsSqueezedNumberKets r i k) =
      if j=k then bsThermalPhotonWeight ((Real.sinh r)^2) j else 0) ∧
    HasSum (fun j : ℕ => (j:ℝ)*bsThermalPhotonWeight ((Real.sinh r)^2) j) ((Real.sinh r)^2))

theorem bsProvePrintedSqueezedThermalMarginals : bsPrintedSqueezedThermalMarginals := by
  intro r _
  have swap (i j : ℕ) : bsSqueezedNumberKets r i j=bsSqueezedNumberKets r j i := by
    by_cases h : i=j
    · subst j
      rfl
    · simp [bsSqueezedNumberKets,h,Ne.symm h]
  have hLeft (i k : ℕ) :
      (∑' j, bsSqueezedNumberKets r i j*bsSqueezedNumberKets r k j) =
        if i=k then bsThermalPhotonWeight ((Real.sinh r)^2) i else 0 := by
    by_cases h : i=k
    · subst k
      rw [if_pos rfl,←bsSqueezingCoefficientSquare]
      simp [bsSqueezedNumberKets,ite_mul,mul_ite,pow_two]
    · rw [if_neg h]
      have hz (j : ℕ) : bsSqueezedNumberKets r i j*bsSqueezedNumberKets r k j=0 := by
        by_cases hij : i=j
        · have hkj : k≠j := fun he => h (hij.trans he.symm)
          simp [bsSqueezedNumberKets,hkj]
        · simp [bsSqueezedNumberKets,hij]
      simp [hz]
  refine ⟨hLeft,fun j k => ?_,bsThermalMeanHasSum _ (sq_nonneg _)⟩
  simpa only [swap j _,swap k _] using hLeft j k

open scoped MatrixOrder

noncomputable def bsPrintedMixedFidelity {I : Type} [Fintype I] [DecidableEq I]
    (ρ σ : Matrix I I ℂ) : ℝ :=
  ((CFC.sqrt ρ * σ * CFC.sqrt ρ).trace.re)^2

noncomputable def bsConventionalMixedFidelity {I : Type} [Fintype I] [DecidableEq I]
    (ρ σ : Matrix I I ℂ) : ℝ :=
  ((CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace.re)^2

lemma bsPrintedMixedFidelityCyclic {I : Type} [Fintype I] [DecidableEq I]
    (ρ σ : Matrix I I ℂ) (hρ : ρ.PosSemidef) : bsPrintedMixedFidelity ρ σ=(((ρ*σ).trace).re)^2 := by
  rw [bsPrintedMixedFidelity,Matrix.trace_mul_cycle,←pow_two,CFC.sq_sqrt ρ hρ.nonneg]

lemma bsBinaryMaxMixedIsDensity : bsDensity (bsMaxMixedDensity 2) := by
  constructor
  · rw [bsMaxMixedDensity,Matrix.posSemidef_diagonal_iff]
    intro i
    norm_num [Complex.le_def]
  · norm_num [bsMaxMixedDensity,Matrix.trace,Fin.sum_univ_two]

def bsPrintedMixedFidelityIdenticalOne : Prop :=
  ∀ (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ), bsDensity ρ → bsPrintedMixedFidelity ρ ρ=1

theorem bsRefutePrintedMixedFidelityIdenticalOne : ¬bsPrintedMixedFidelityIdenticalOne := by
  intro h
  have hρ := h 2 _ bsBinaryMaxMixedIsDensity
  rw [bsPrintedMixedFidelityCyclic _ _ bsBinaryMaxMixedIsDensity.1] at hρ
  norm_num [bsMaxMixedDensity,Matrix.trace,Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_two] at hρ

def bsApplyFiniteEncoder {I O : Type} [Fintype I] [Fintype O] [DecidableEq I]
    (A : BsFiniteEncoder I O) (ρ : Matrix I I ℂ) : Matrix O O ℂ :=
  ∑ j, A.operators j * ρ * (A.operators j)ᴴ

def bsTensorWithSharedResource {I : Type} {a b : ℕ}
    (ρ : Matrix I I ℂ) (R : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) :
    Matrix (I × Fin a × Fin b) (I × Fin a × Fin b) ℂ :=
  fun x y => ρ x.1 y.1 * R x.2 y.2

def bsQuantumSimulationCode {d out d' out' : ℕ} (N : BsChannel d out) (M : BsChannel d' out')
    (n m : ℕ) (ε : ℝ) (F : Matrix (Fin m → Fin out') (Fin m → Fin out') ℂ →
      Matrix (Fin m → Fin out') (Fin m → Fin out') ℂ → ℝ) : Prop :=
  ∃ (a b : ℕ) (shared : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ)
    (encode : BsFiniteEncoder ((Fin m → Fin d') × Fin a) (Fin n → Fin d))
    (decode : BsFiniteEncoder ((Fin n → Fin out) × Fin b) (Fin m → Fin out')),
    bsDensity shared ∧ ∀ ψ : (Fin m → Fin d') → ℂ,
      (∑ x, ψ x*star (ψ x))=1 →
        let source := bsPureDensity ψ
        let given := (bsTensorWithSharedResource source shared).submatrix
          (Equiv.prodAssoc (Fin m → Fin d') (Fin a) (Fin b))
          (Equiv.prodAssoc (Fin m → Fin d') (Fin a) (Fin b))
        let sent := bsAliceKrausOnEPR b encode given
        let received := bsBlockNOnBobsResource N n b sent
        let simulated := bsApplyFiniteEncoder decode received
        let target := bsKrausApplyPower M m source
        bsDensity simulated ∧ 1-ε<F target simulated

def bsSimulationUnitRate {d out d' out' : ℕ} (N : BsChannel d out) (M : BsChannel d' out')
    (F : (m : ℕ) → Matrix (Fin m → Fin out') (Fin m → Fin out') ℂ →
      Matrix (Fin m → Fin out') (Fin m → Fin out') ℂ → ℝ) : Prop :=
  ∀ (ε η : ℝ), 0<ε → 0<η → ∀ L : ℕ,
    ∃ n m : ℕ, L≤n ∧ 0<n ∧ bsQuantumSimulationCode N M n m ε (F m) ∧
      1-η<(m:ℝ)/(n:ℝ)

def bsPrintedQuantumReverseShannonConjecture : Prop :=
  ∀ (d out d' out' : ℕ) (N : BsChannel d out) (M : BsChannel d' out'),
    0<d → 0<out → 0<d' → 0<out' →
    sSup (bsOperationalEARates N)=sSup (bsOperationalEARates M) →
      bsSimulationUnitRate N M (fun _ => bsPrintedMixedFidelity) ∧
      bsSimulationUnitRate M N (fun _ => bsPrintedMixedFidelity)

def bsConventionalQuantumReverseShannonConjecture : Prop :=
  ∀ (d out d' out' : ℕ) (N : BsChannel d out) (M : BsChannel d' out'),
    0<d → 0<out → 0<d' → 0<out' →
    sSup (bsOperationalEARates N)=sSup (bsOperationalEARates M) →
      bsSimulationUnitRate N M (fun _ => bsConventionalMixedFidelity) ∧
      bsSimulationUnitRate M N (fun _ => bsConventionalMixedFidelity)
noncomputable def bsReplacementAmplitude : ℂ := ((Real.sqrt (1/2):ℝ):ℂ)

lemma bsReplacementAmplitudeStar : star bsReplacementAmplitude=bsReplacementAmplitude := by
  simp [bsReplacementAmplitude]

lemma bsReplacementAmplitudeSquare : bsReplacementAmplitude*bsReplacementAmplitude=(1/2:ℂ) := by
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num]
  exact bsSquareRootCoercion (1/2) (by norm_num)

noncomputable def bsReplacementKrausOp (j : Fin 2) : Matrix (Fin 2) (Fin 1) ℂ :=
  fun i _ => if i=j then bsReplacementAmplitude else 0

noncomputable def bsUniformReplacementChannel : BsChannel 1 2 where
  count := 2
  operators := bsReplacementKrausOp
  complete := by
    show (∑ j : Fin 2, (bsReplacementKrausOp j)ᴴ * bsReplacementKrausOp j)=1
    rw [Fin.sum_univ_two]
    ext i j
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,bsReplacementKrausOp,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num [bsReplacementAmplitudeStar,bsReplacementAmplitudeSquare]

lemma bsUniformReplacementTensorEntry {m : ℕ} (j x : Fin m → Fin 2) (y : Fin m → Fin 1) :
    bsTensorKrausOperator bsUniformReplacementChannel m j x y =
      if x=j then bsReplacementAmplitude^m else 0 := by
  unfold bsTensorKrausOperator bsUniformReplacementChannel bsReplacementKrausOp
  by_cases h : x=j
  · subst x
    simp
  · obtain ⟨i,hi⟩ : ∃ i, x i≠j i := by
      by_contra! he
      exact h (funext he)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

noncomputable def bsUniformReplacementPowerState (m : ℕ) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ := ((1/2:ℂ)^m) • 1

lemma bsUniformReplacementPowerAction (m : ℕ)
    (A : Matrix (Fin m → Fin 1) (Fin m → Fin 1) ℂ) (hA : A.trace=1) :
    bsKrausApplyPower bsUniformReplacementChannel m A=bsUniformReplacementPowerState m := by
  classical
  letI : Unique (Fin m → Fin 1) := ⟨⟨fun _ => 0⟩,fun f => funext fun _ => Subsingleton.elim _ _⟩
  have hEntry : A default default=1 := by
    simpa only [Matrix.trace,Matrix.diag_apply,Fintype.sum_unique] using hA
  have each (j x y : Fin m → Fin 2) :
      (bsTensorKrausOperator bsUniformReplacementChannel m j * A *
        (bsTensorKrausOperator bsUniformReplacementChannel m j)ᴴ) x y =
          if x=j ∧ y=j then (1/2:ℂ)^m else 0 := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_unique,hEntry,
      bsUniformReplacementTensorEntry,mul_one]
    by_cases hx : x=j <;> by_cases hy : y=j <;>
      simp [hx,hy,star_pow,bsReplacementAmplitudeStar,←mul_pow,bsReplacementAmplitudeSquare]
  ext x y
  simp only [bsKrausApplyPower,Matrix.sum_apply]
  change (∑ c : Fin m → Fin 2, _) = _
  simp_rw [each]
  unfold bsUniformReplacementPowerState
  by_cases h : x=y
  · subst y
    simp [Matrix.one_apply,Finset.sum_ite_eq']
  · have h₀ (j : Fin m → Fin 2) : ¬(x=j ∧ y=j) := fun e => h (e.1.trans e.2.symm)
    simp [h₀,Matrix.one_apply,h]

lemma bsUniformReplacementPowerPositive (m : ℕ) : (bsUniformReplacementPowerState m).PosSemidef := by
  have he : bsUniformReplacementPowerState m =
      Matrix.diagonal (fun _ : Fin m → Fin 2 => ((1/2:ℂ)^m)) := by
    ext i j
    by_cases hij : i=j <;> simp [bsUniformReplacementPowerState,Matrix.one_apply,Matrix.diagonal_apply,hij]
  rw [he,Matrix.posSemidef_diagonal_iff]
  intro i
  exact pow_nonneg (by norm_num [Complex.le_def] : (0:ℂ)≤1/2) _

lemma bsUniformReplacementPrintedFidelity (m : ℕ)
    (σ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (hσ : bsDensity σ) :
    bsPrintedMixedFidelity (bsUniformReplacementPowerState m) σ=((1/2:ℝ)^m)^2 := by
  rw [bsPrintedMixedFidelityCyclic _ _ (bsUniformReplacementPowerPositive m)]
  rw [bsUniformReplacementPowerState,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,hσ.2]
  simp only [smul_eq_mul,mul_one]
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num, ←Complex.ofReal_pow, Complex.ofReal_re]

theorem bsRefuteLiteralQuantumReverseShannonConjecture : ¬bsPrintedQuantumReverseShannonConjecture := by
  intro h
  obtain ⟨forward,_⟩ := h 1 2 1 2 bsUniformReplacementChannel bsUniformReplacementChannel
    (by decide) (by decide) (by decide) (by decide) rfl
  obtain ⟨n,m,_,hn,hCode,hRate⟩ := forward (1/2) (1/2) (by norm_num) (by norm_num) 0
  have hm : 0<m := by
    by_contra! h
    have hm0 : m=0 := by omega
    simp [hm0] at hRate
    linarith
  obtain ⟨a,b,R,A,B,_,hSim⟩ := hCode
  letI : Unique (Fin m → Fin 1) := ⟨⟨fun _ => 0⟩,fun f => funext fun _ => Subsingleton.elim _ _⟩
  let ψ : (Fin m → Fin 1) → ℂ := fun _ => 1
  have hψ : (∑ x, ψ x*star (ψ x))=1 := by simp [ψ,Fintype.sum_unique]
  have hTrace : (bsPureDensity ψ).trace=1 := by simpa [Matrix.trace,bsPureDensity] using hψ
  obtain ⟨hDensity,hGood⟩ := hSim ψ hψ
  have hTarget := bsUniformReplacementPowerAction m (bsPureDensity ψ) hTrace
  dsimp only at hGood
  rw [hTarget,bsUniformReplacementPrintedFidelity _ _ hDensity] at hGood
  have hsmall : (1/2:ℝ)^m≤1/2 := by
    simpa using (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) hm)
  have hsmall0 : 0≤(1/2:ℝ)^m := by positivity
  nlinarith
/- The number bases are countable. Writing a trace-class operator as an absolutely
summable rank-one expansion alludes to no finite-dimensional cutoff. -/
abbrev BsNumberKernel (I J : Type) := I → J → ℂ

def bsL2NormOne {I : Type} (v : I → ℂ) : Prop := HasSum (fun i => ‖v i‖^2) (1:ℝ)

def bsNuclearKernel {I J : Type} (A : BsNumberKernel I J) : Prop :=
  ∃ a : ℕ → ℂ, ∃ u : ℕ → I → ℂ, ∃ v : ℕ → J → ℂ,
    Summable (fun n => ‖a n‖) ∧
    (∀ n, bsL2NormOne (u n) ∧ bsL2NormOne (v n)) ∧
    ∀ i j, HasSum (fun n => a n * u n i * star (v n j)) (A i j)

def bsNumberPositive {I : Type} (A : BsNumberKernel I I) : Prop :=
  (∀ i j, A i j = star (A j i)) ∧
    ∀ (F : Finset I) (v : I → ℂ),
      0 ≤ (∑ i ∈ F, ∑ j ∈ F, star (v i) * A i j * v j).re

def bsNumberDensity {I : Type} (A : BsNumberKernel I I) : Prop :=
  bsNuclearKernel A ∧ bsNumberPositive A ∧ HasSum (fun i => (A i i).re) 1

noncomputable def bsNumberTrace {I : Type} (A : BsNumberKernel I I) : ℂ := ∑' i, A i i

def bsInfiniteApplyLeft {I O R : Type} (T : BsNumberKernel I I → BsNumberKernel O O)
    (A : BsNumberKernel (I×R) (I×R)) : BsNumberKernel (O×R) (O×R) :=
  fun i j => T (fun x y => A (x,i.2) (y,j.2)) i.1 j.1

structure BsNumberChannel (I O : Type) where
  act : BsNumberKernel I I → BsNumberKernel O O
  map_add : ∀ A B, bsNuclearKernel A → bsNuclearKernel B → act (A+B)=act A+act B
  map_smul : ∀ (c : ℂ) A, bsNuclearKernel A → act (c • A)=c • act A
  trace_class : ∀ A, bsNuclearKernel A → bsNuclearKernel (act A)
  trace_preserving : ∀ A, bsNuclearKernel A → bsNumberTrace (act A)=bsNumberTrace A
  complete_positive : ∀ r : ℕ, ∀ A : BsNumberKernel (I×Fin r) (I×Fin r),
    bsNuclearKernel A → bsNumberPositive A → bsNumberPositive (bsInfiniteApplyLeft act A)

noncomputable def bsInfiniteAdjoint {I J : Type} (A : BsNumberKernel I J) : BsNumberKernel J I :=
  fun i j => star (A j i)

noncomputable def bsInfiniteProduct {I J K : Type} (A : BsNumberKernel I J) (B : BsNumberKernel J K) :
    BsNumberKernel I K := fun i j => ∑' x, A i x * B x j

noncomputable def bsNumberIdentity {I : Type} [DecidableEq I] : BsNumberKernel I I :=
  fun i j => if i=j then 1 else 0

noncomputable def bsCoherentNumberVector (α : ℂ) (i : ℕ) : ℂ :=
  (Real.exp (-‖α‖^2/2):ℂ) * α^i / (Real.sqrt (i.factorial:ℝ):ℂ)

noncomputable def bsInfiniteThermal (S : ℝ) : BsNumberKernel ℕ ℕ :=
  fun i j => if i=j then (bsThermalPhotonWeight S i:ℂ) else 0

def bsOpticalDisplacements (D : ℂ → BsNumberKernel ℕ ℕ) : Prop :=
  (∀ α, bsInfiniteProduct (D α) (bsInfiniteAdjoint (D α))=bsNumberIdentity ∧
    bsInfiniteProduct (bsInfiniteAdjoint (D α)) (D α)=bsNumberIdentity ∧
    (∀ i, bsL2NormOne (D α i)) ∧ (∀ j, bsL2NormOne (fun i => D α i j))) ∧
  ∀ α β i, HasSum (fun j => D α i j * bsCoherentNumberVector β j)
    (bsCoherentNumberVector (α+β) i * Complex.exp (Complex.I * (((α*star β).im:ℝ):ℂ)))

def bsPrintedOneModeGaussian (T : BsNumberChannel ℕ ℕ) (D : ℂ → BsNumberKernel ℕ ℕ)
    (k N : ℝ) : Prop := bsOpticalDisplacements D ∧
  ∀ α : ℂ,
    let β := ((k^2:ℝ):ℂ)*α
    (k≤1 → T.act (bsPureDensity (bsCoherentNumberVector α)) =
      bsInfiniteProduct (bsInfiniteProduct (D β) (bsInfiniteThermal N)) (bsInfiniteAdjoint (D β))) ∧
    (1≤k → T.act (bsPureDensity (bsCoherentNumberVector α)) =
      bsInfiniteProduct (bsInfiniteProduct (D β) (bsInfiniteThermal (N+k^2-1)))
        (bsInfiniteAdjoint (D β)))

structure BsGaussianPowers (T : BsNumberChannel ℕ ℕ) where
  power : (n : ℕ) → BsNumberChannel (Fin n → ℕ) (Fin n → ℕ)
  action_on_products : ∀ (n : ℕ) (A : Fin n → BsNumberKernel ℕ ℕ),
    (∀ i, bsNuclearKernel (A i)) →
    (power n).act (fun x y => ∏ i, A i (x i) (y i)) =
      fun x y => ∏ i, T.act (A i) (x i) (y i)

def bsNumberEnergy {I : Type} (energy : I → ℕ) (A : BsNumberKernel I I) (e : ℝ) : Prop :=
  HasSum (fun i => (energy i:ℝ) * (A i i).re) e

def bsCountablePOVM {I : Type} [DecidableEq I] {m : ℕ}
    (B : (Fin m → Bool) → BsNumberKernel I I) : Prop :=
  (∀ b, bsNumberPositive (B b)) ∧ (∀ i j, (∑ b, B b i j)=bsNumberIdentity i j)

noncomputable def bsNumberExpectation {I : Type} (A B : BsNumberKernel I I) : ℝ :=
  (bsNumberTrace (bsInfiniteProduct A B)).re

def bsGaussianCode {T : BsNumberChannel ℕ ℕ} (P : BsGaussianPowers T)
    (S : ℝ) (n m : ℕ) (ε : ℝ) : Prop :=
  ∃ r : ℕ, 0<r ∧ ∃ A : (Fin m → Bool) → BsNumberChannel (Fin r) (Fin n → ℕ),
    ∃ B : (Fin m → Bool) → BsNumberKernel ((Fin n → ℕ)×Fin r) ((Fin n → ℕ)×Fin r),
    bsCountablePOVM B ∧
    let input := fun b => bsInfiniteApplyLeft (A b).act (bsMaxEntDensity r)
    ∃ e : (Fin m → Bool) → ℝ,
      (∀ b, bsNumberEnergy (fun x => ∑ j, x.1 j) (input b) (e b)) ∧
      (∑ b, e b)/(2^m:ℝ)≤n*S ∧
      ∀ b, 1-ε < bsNumberExpectation
        (bsInfiniteApplyLeft (P.power n).act (input b)) (B b)

def bsGaussianRates {T : BsNumberChannel ℕ ℕ} (P : BsGaussianPowers T) (S : ℝ) : Set ℝ :=
  {c | ∀ ε η : ℝ, 0<ε → 0<η → ∀ n₀ : ℕ, ∃ n m : ℕ, 0<n ∧ n₀≤n ∧
    bsGaussianCode P S n m ε ∧ c-η < (m:ℝ)/n}

def bsNumberOrthonormalFamily {I : Type} (u : ℕ → I → ℂ) : Prop :=
  ∀ i j, HasSum (fun x => star (u i x)*u j x) (bsNumberIdentity i j)

def bsNumberEntropy {I : Type} (A : BsNumberKernel I I) (H : ℝ) : Prop :=
  ∃ p : ℕ → ℝ, ∃ u : ℕ → I → ℂ,
    (∀ i, 0≤p i) ∧ HasSum p 1 ∧ bsNumberOrthonormalFamily u ∧
    (∀ i j, HasSum (fun k => (p k:ℂ)*u k i*star (u k j)) (A i j)) ∧
    HasSum (fun k => -(p k * bsLogTwo (p k))) H

def bsNumberPurifies (A : BsNumberKernel ℕ ℕ) (ψ : ℕ×ℕ → ℂ) : Prop :=
  bsL2NormOne ψ ∧ ∀ i j, HasSum (fun r : ℕ => ψ (i,r)*star (ψ (j,r))) (A i j)

def bsNumberInformationValues (T : BsNumberChannel ℕ ℕ) (S : ℝ) : Set ℝ :=
  {c | ∃ A : BsNumberKernel ℕ ℕ, ∃ ψ : ℕ×ℕ → ℂ, ∃ e hA hB hAB : ℝ,
    bsNumberDensity A ∧ bsNumberEnergy id A e ∧ e≤S ∧ bsNumberPurifies A ψ ∧
    bsNumberEntropy A hA ∧ bsNumberEntropy (T.act A) hB ∧
    bsNumberEntropy (bsInfiniteApplyLeft T.act (bsPureDensity ψ)) hAB ∧ c=hA+hB-hAB}

/- PDF pp.29–30, Eq. (74) is interpreted with its printed displacement k²α.
Eq. (75)–(77) claim both operational capacity and an energy-constrained maximum,
with the thermal state attaining it and the stated three entropy contributions. -/
def bsPrintedGaussianOneModeCapacity : Prop :=
  ∀ k N S : ℝ, 0≤k → 0≤N → 0≤S →
    ∀ (T : BsNumberChannel ℕ ℕ) (D : ℂ → BsNumberKernel ℕ ℕ) (P : BsGaussianPowers T),
      bsPrintedOneModeGaussian T D k N →
      let temp := bsInfiniteThermal S
      let output := bsGaussianOutputEnergy k N S
      let d := bsGaussianEntropyDiscriminant k N S
      let hIn := bsThermalEntropyFormula S
      let hOut := bsThermalEntropyFormula output
      let hBoth := bsThermalEntropyFormula ((d+output-S-1)/2) +
        bsThermalEntropyFormula ((d-output+S-1)/2)
      sSup (bsGaussianRates P S)=bsPrintedGaussianCE k N S ∧
      IsGreatest (bsNumberInformationValues T S) (bsPrintedGaussianCE k N S) ∧
      bsNumberDensity temp ∧ bsNumberEnergy id temp S ∧ bsNumberEntropy temp hIn ∧
      bsNumberEnergy id (T.act temp) output ∧ bsNumberEntropy (T.act temp) hOut ∧
      ∃ ψ : ℕ×ℕ → ℂ, bsNumberPurifies temp ψ ∧
        bsNumberEntropy (bsInfiniteApplyLeft T.act (bsPureDensity ψ)) hBoth
noncomputable def bsIndependentOutputWeight {d out n : ℕ} (P : Fin d → Fin out → ℝ)
    (x : Fin n → Fin d) (y : Fin n → Fin out) : ℝ := ∏ i, P (x i) (y i)

noncomputable def bsOutputFrequencyMean {d out n : ℕ} (P : Fin d → Fin out → ℝ)
    (x : Fin n → Fin d) (j : Fin out) : ℝ := ∑ i, P (x i) j

/- Eq. (37) identifies the expectation with (ωₖ+Δ'ₖ)mn. Eq. (38) places the
inside-window event, with a strict absolute-value comparison, on the left. -/
def bsPrintedChernoffCentralWindow : Prop :=
  ∀ d out m n : ℕ, 0<d → 0<out → 0<m → 0<n →
    ∀ (P : Fin d → Fin out → ℝ) (ρ : Fin d → ℝ)
      (x : Fin (m*n) → Fin d) (j : Fin out) (δ₁ δ : ℝ),
      (∀ i, bsProbability (P i)) → bsProbability ρ →
      x∈bsSupportedFrequencyWindow ρ (m*n) δ₁ → 0<δ₁ → 0<δ →
      (∑ y : Fin (m*n) → Fin out,
        if |(bsFrequencyCount y j:ℝ)-bsOutputFrequencyMean P x j| < δ*(m*n:ℕ)
        then bsIndependentOutputWeight P x y else 0) < 2*Real.exp (-2*δ^2*(m*n:ℕ))

theorem bsRefutePrintedChernoffCentralWindow : ¬bsPrintedChernoffCentralWindow := by
  intro h
  let P : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  let ρ : Fin 1 → ℝ := fun _ => 1
  let x : Fin (1*2) → Fin 1 := fun _ => 0
  have hP : ∀ i, bsProbability (P i) := by intro i; simp [bsProbability,P,Fin.sum_univ_one]
  have hρ : bsProbability ρ := by simp [bsProbability,ρ,Fin.sum_univ_one]
  have hcount : ∀ (y : Fin (1*2) → Fin 1) (a : Fin 1), bsFrequencyCount y a=2 := by
    intro y a
    simp [bsFrequencyCount, Subsingleton.elim (y _) a]
  have hx : x∈bsSupportedFrequencyWindow ρ (1*2) 1 := by
    simp [bsSupportedFrequencyWindow,ρ,hcount,x]
  have hp := h 1 1 1 2 (by decide) (by decide) (by decide) (by decide) P ρ x 0 1 1 hP hρ hx (by norm_num) (by norm_num)
  have hmean : bsOutputFrequencyMean P x 0=2 := by simp [bsOutputFrequencyMean,P]
  have hprob : (∑ y : Fin (1*2) → Fin 1, bsIndependentOutputWeight P x y)=1 := by
    simp [bsIndependentOutputWeight,P,Fintype.card_fun]
  have hcentral : ∀ y : Fin (1*2) → Fin 1,
      |(bsFrequencyCount y 0:ℝ)-bsOutputFrequencyMean P x 0| < (1:ℝ)*(1*2:ℕ) := by
    intro y
    norm_num [hcount,hmean]
  simp_rw [if_pos (hcentral _)] at hp
  rw [hprob] at hp
  norm_num at hp
  have hExp : 2<Real.exp (4:ℝ) := by nlinarith [Real.add_one_le_exp (4:ℝ)]
  rw [Real.exp_neg,←div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos 4), one_mul] at hp
  exact (not_lt_of_ge hExp.le) hp

lemma bsBinaryEntropyExpanded (x : ℝ) :
    bsBinaryEntropy x = -(1-x)*bsLogTwo (1-x)-x*bsLogTwo x := by
  unfold bsBinaryEntropy bsDiscreteEntropy
  rw [Fin.sum_univ_two]
  simp
  ring

lemma bsLogTwoAtZeroRight : Tendsto bsLogTwo (𝓝[>] (0:ℝ)) atBot :=
  Real.tendsto_log_nhdsGT_zero.atBot_div_const (Real.log_pos (by norm_num : (1:ℝ)<2))

lemma bsOneMinusApproachesZeroRight : Tendsto (fun p : ℝ => 1-p) (𝓝[<] (1:ℝ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : ContinuousAt (fun p : ℝ => 1-p) 1 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mem_nhdsWithin (a := (1:ℝ)) (s := Set.Iio 1)] with p hp
    exact sub_pos.mpr (Set.mem_Iio.mp hp)

lemma bsBinaryEntropyScaledLimit (u : ℝ → ℝ) (c : ℝ) (hc : 0<c)
    (hu : Tendsto u (𝓝[<] (1:ℝ)) (𝓝 c)) :
    Tendsto (fun p => bsBinaryEntropy ((1-p)*u p)/(-(1-p)*bsLogTwo (1-p)))
      (𝓝[<] (1:ℝ)) (𝓝 c) := by
  let q : ℝ → ℝ := fun p => (1-p)*u p
  let g : ℝ → ℝ := fun x => -(1-x)*bsLogTwo (1-x)
  have huPos : ∀ᶠ p in 𝓝[<] (1:ℝ), 0<u p :=
    hu.eventually (Ioi_mem_nhds hc)
  have hpLt : ∀ᶠ p in 𝓝[<] (1:ℝ), p<1 := eventually_mem_nhdsWithin
  have hpPos : ∀ᶠ p in 𝓝[<] (1:ℝ), 0<p :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))
  have hq : Tendsto q (𝓝[<] (1:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [q] using (bsOneMinusApproachesZeroRight.mono_right nhdsWithin_le_nhds).mul hu
    · filter_upwards [hpLt,huPos] with p h₁ h₂
      exact mul_pos (sub_pos.mpr h₁) h₂
  have hLog : Tendsto (fun p : ℝ => bsLogTwo (1-p)) (𝓝[<] (1:ℝ)) atBot :=
    bsLogTwoAtZeroRight.comp bsOneMinusApproachesZeroRight
  have hULog : Tendsto (fun p => bsLogTwo (u p)) (𝓝[<] (1:ℝ)) (𝓝 (bsLogTwo c)) :=
    ((Real.continuousAt_log hc.ne').div_const (Real.log 2)).tendsto.comp hu
  have hgD : DifferentiableAt ℝ g (0:ℝ) := by
    have hd : DifferentiableAt ℝ (fun x : ℝ => 1-x) 0 := by fun_prop
    have hdlog := (Real.differentiableAt_log (by norm_num : 1-(0:ℝ)≠0)).comp 0 hd
    exact hd.neg.mul (hdlog.div_const _)
  have hg0 : g 0=0 := by simp [g,bsLogTwo]
  have hSlope : Tendsto (fun p => g (q p)/q p) (𝓝[<] (1:ℝ)) (𝓝 (deriv g 0)) := by
    have hg := hgD.hasDerivAt.tendsto_slope_zero_right.comp hq
    simpa only [q,Function.comp_def,hg0,zero_add,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using hg
  have hsmooth := (hu.mul hSlope).div_atBot hLog
  have hsmall := hULog.div_atBot hLog
  have ht := (hu.mul (tendsto_const_nhds.add hsmall :
    Tendsto (fun p => 1+bsLogTwo (u p)/bsLogTwo (1-p)) (𝓝[<] (1:ℝ)) (𝓝 (1+0)))).sub hsmooth
  have ht' : Tendsto (fun p => u p*(1+bsLogTwo (u p)/bsLogTwo (1-p)) -
      u p*(g (q p)/q p)/bsLogTwo (1-p)) (𝓝[<] (1:ℝ)) (𝓝 c) := by simpa using ht
  apply ht'.congr'
  filter_upwards [hpLt,hpPos,huPos] with p h₁ h₂ h₃
  have hδ : 1-p≠0 := (sub_pos.mpr h₁).ne'
  have hlog : bsLogTwo (1-p)≠0 :=
    div_ne_zero (Real.log_neg (sub_pos.mpr h₁) (by linarith)).ne
      (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have hqEq : bsLogTwo (q p)=bsLogTwo (1-p)+bsLogTwo (u p) := by
    dsimp [q,bsLogTwo]
    rw [Real.log_mul hδ h₃.ne',add_div]
  rw [bsBinaryEntropyExpanded]
  change _ = (g (q p)-q p*bsLogTwo (q p))/(-(1-p)*bsLogTwo (1-p))
  rw [hqEq]
  unfold q
  field_simp [hδ,hlog,h₃.ne']
  <;> ring

lemma bsDampingEntropySmallEigenvalue (x : ℝ) :
    Tendsto (fun p : ℝ => (2*p*x^2)/(1+Real.sqrt (1-4*p*(1-p)*x^2)))
      (𝓝[<] (1:ℝ)) (𝓝 (x^2)) := by
  let b : ℝ → ℝ := fun p => 1-4*p*(1-p)*x^2
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hb1 : b 1=1 := by simp [b]
  have ha : ContinuousAt (fun p : ℝ => 2*p*x^2) 1 := by fun_prop
  have hd : ContinuousAt (fun p : ℝ => 1+Real.sqrt (b p)) 1 :=
    continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp hb.continuousAt)
  have hdn : 1+Real.sqrt (b 1)≠0 := by rw [hb1,Real.sqrt_one]; norm_num
  have hs : ContinuousAt (fun p : ℝ => (2*p*x^2)/(1+Real.sqrt (b p))) 1 := by
    exact ha.div hd hdn
  convert hs.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ))) using 1
  simp [hb1,Real.sqrt_one]
  ring

set_option maxHeartbeats 1800000 in
theorem bsProvePrintedDampingFixedStateAsymptotics : bsPrintedDampingFixedStateAsymptotics := by
  intro x hx hx1
  let e : ℝ → ℝ := fun p => -(1-p)*bsLogTwo (1-p)
  have hp1 : ∀ᶠ p in 𝓝[<] (1:ℝ), p<1 := eventually_mem_nhdsWithin
  have hEp : Tendsto (fun p => bsBinaryEntropy ((1-p)*x)/e p) (𝓝[<] (1:ℝ)) (𝓝 x) :=
    bsBinaryEntropyScaledLimit (fun _ => x) x hx tendsto_const_nhds
  constructor
  · let f : ℝ → ℝ := fun p => bsBinaryEntropy (p*x)
    have hx0 : x≠0 := hx.ne'
    have hx10 : 1-x≠0 := (sub_pos.mpr hx1).ne'
    have hdiff : DifferentiableAt ℝ f (1:ℝ) := by
      unfold f
      simp_rw [bsBinaryEntropyExpanded]
      have hX : DifferentiableAt ℝ (fun p : ℝ => p*x) 1 := by fun_prop
      have hY : DifferentiableAt ℝ (fun p : ℝ => 1-p*x) 1 := by fun_prop
      have hlX := (Real.differentiableAt_log (by simpa using hx0 : (1:ℝ)*x≠0)).comp 1 hX
      have hlY := (Real.differentiableAt_log (by simpa using hx10 : 1-(1:ℝ)*x≠0)).comp 1 hY
      exact (hY.neg.mul (hlY.div_const _)).sub (hX.mul (hlX.div_const _))
    have hSlope := hdiff.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)
    have hLog := bsLogTwoAtZeroRight.comp bsOneMinusApproachesZeroRight
    have hb := hSlope.neg.div_atBot hLog
    have hb' : Tendsto (fun p => (bsBinaryEntropy x-bsBinaryEntropy (p*x))/e p)
        (𝓝[<] (1:ℝ)) (𝓝 0) := by
      apply hb.congr'
      filter_upwards with p
      simp only [slope_def_field, f, one_mul, e]
      rw [show -(1-p)=p-1 by ring]
      simp only [Function.comp_apply]
      rw [←neg_div,neg_sub,div_div]
    have h := (hEp.add hb').div_const x
    simp only [add_zero, div_self hx0] at h
    apply h.congr'
    filter_upwards with p
    unfold bsDampingEAObjective e
    rw [←add_div,div_div]
    ring_nf
  · let v : ℝ → ℝ := fun p => (2*p*x^2)/(1+Real.sqrt (1-4*p*(1-p)*x^2))
    have hCp := bsBinaryEntropyScaledLimit v (x^2) (sq_pos_of_pos hx)
      (bsDampingEntropySmallEigenvalue x)
    have h : Tendsto (fun p => (bsBinaryEntropy ((1-p)*x)/e p-
          bsBinaryEntropy ((1-p)*v p)/e p)/(x*(1-x))) (𝓝[<] (1:ℝ)) (𝓝 1) := by
      have hl := (hEp.sub hCp).div_const (x*(1-x))
      rwa [show x-x^2=x*(1-x) by ring,div_self (mul_ne_zero hx.ne' (sub_pos.mpr hx1).ne')] at hl
    have hRad : ∀ᶠ p in 𝓝[<] (1:ℝ), 0≤1-4*p*(1-p)*x^2 := by
      have hcont : ContinuousAt (fun p : ℝ => 1-4*p*(1-p)*x^2) 1 := by fun_prop
      have hl : Tendsto (fun p : ℝ => 1-4*p*(1-p)*x^2) (𝓝[<] (1:ℝ)) (𝓝 1) := by
        simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
      filter_upwards [hl.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with p ha using ha.le
    apply h.congr'
    filter_upwards [hRad] with p hR
    have hsqrt := Real.sq_sqrt hR
    have hsum : 1+Real.sqrt (1-4*p*(1-p)*x^2)≠0 := by positivity
    have heq : (1-p)*v p=(1-Real.sqrt (1-4*p*(1-p)*x^2))/2 := by
      unfold v
      generalize Real.sqrt (1-4*p*(1-p)*x^2)=r at hsqrt hsum ⊢
      apply (eq_div_iff (by norm_num : (2:ℝ)≠0)).2
      field_simp [hsum]
      nlinarith
    unfold bsDampingHolevoObjective e
    rw [heq,←sub_div,div_div]
    ring_nf

def bsPrintedDampingEAFixedStateAsymptotic : Prop :=
  ∀ x : ℝ, 0<x → x<1 →
    Tendsto (fun p => bsDampingEAObjective p x/(-x*(1-p)*bsLogTwo (1-p))) (𝓝[<] (1:ℝ)) (𝓝 1)

def bsPrintedDampingHolevoFixedStateAsymptotic : Prop :=
  ∀ x : ℝ, 0<x → x<1 →
    Tendsto (fun p => bsDampingHolevoObjective p x/(-x*(1-x)*(1-p)*bsLogTwo (1-p)))
      (𝓝[<] (1:ℝ)) (𝓝 1)

theorem bsProvePrintedDampingEAFixedStateAsymptotic : bsPrintedDampingEAFixedStateAsymptotic :=
  fun x hx hx' => (bsProvePrintedDampingFixedStateAsymptotics x hx hx').1

theorem bsProvePrintedDampingHolevoFixedStateAsymptotic : bsPrintedDampingHolevoFixedStateAsymptotic :=
  fun x hx hx' => (bsProvePrintedDampingFixedStateAsymptotics x hx hx').2
/- The sentence after Eq. (87) compares both unsqueezed bounds at k=1.
The classical simulator's variance N-1 is required to be positive. -/
def bsPrintedZeroSqueezingBoundReduction : Prop :=
  ∀ N S : ℝ, 1<N → 0≤S →
    bsLogTwo (1+bsUpperSqueezeFactor N S 1)=
      bsLogTwo (1+(S+1)/(N/(1:ℝ)^2-1)) ∧
    bsLogTwo (1+bsUpperSqueezeFactor N S 1)=
      bsLogTwo (1+(1:ℝ)^2*(S+1)/(N-1)) ∧
    bsLogTwo (1+bsLowerSqueezeFactor N S 1)=
      bsLogTwo (1+(1:ℝ)^2*S/(N+1)) ∧
    bsLogTwo (1+bsLowerSqueezeFactor N S 1)=
      bsLogTwo (1+S/(N/(1:ℝ)^2+1))

theorem bsProvePrintedZeroSqueezingBoundReduction : bsPrintedZeroSqueezingBoundReduction := by
  intro N S hN _
  have hu : bsUpperSqueezeFactor N S 1=(S+1)/(N-1) := by
    unfold bsUpperSqueezeFactor
    field_simp [sub_ne_zero.mpr hN.ne']
    ring
  have hl : bsLowerSqueezeFactor N S 1=S/(N+1) := by
    unfold bsLowerSqueezeFactor
    have hn : N+1≠0 := by linarith
    field_simp [hn]
    ring
  simp [hu,hl]

open Matrix

def bsTablePartialKraus {d out : ℕ} (w : ℝ) (mask : Fin d → Bool) (f : Fin d → Fin out) :
    Matrix (Fin out) (Fin d) ℂ := fun y x => if mask x=true ∧ y=f x then (w:ℂ) else 0

theorem bsTablePartialGram {d out : ℕ} (w : ℝ) (mask : Fin d → Bool) (f : Fin d → Fin out)
    (inj : ∀ x y, mask x=true → mask y=true → f x=f y → x=y) (x y : Fin d) :
    ((bsTablePartialKraus w mask f)ᴴ * bsTablePartialKraus w mask f) x y =
      if x=y ∧ mask x=true then ((w^2:ℝ):ℂ) else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : x=y ∧ mask x=true
  · obtain ⟨rfl,hm⟩ := h
    rw [Finset.sum_eq_single (f x)]
    · simp [bsTablePartialKraus,hm,pow_two]
    · intro z _ hz
      simp [bsTablePartialKraus,hm,hz]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hx : mask x=true ∧ z=f x
    · by_cases hy : mask y=true ∧ z=f y
      · exact (h ⟨inj x y hx.1 hy.1 (hx.2.symm.trans hy.2),hx.1⟩).elim
      · simp only [bsTablePartialKraus,ite_eq_right hy,mul_zero]
    · simp only [Matrix.conjTranspose_apply,bsTablePartialKraus,ite_eq_right hx,star_zero,zero_mul]

noncomputable def bsTableBasisChannel {d out k : ℕ} (w : Fin k → ℝ)
    (mask : Fin k → Fin d → Bool) (f : Fin k → Fin d → Fin out)
    (inj : ∀ j x y, mask j x=true → mask j y=true → f j x=f j y → x=y)
    (mass : ∀ x, (∑ j, if mask j x=true then (w j)^2 else 0)=1) : BsChannel d out where
  count := k
  operators := fun j => bsTablePartialKraus (w j) (mask j) (f j)
  complete := by
    ext x y
    simp only [Matrix.sum_apply]
    simp_rw [bsTablePartialGram _ _ _ (inj _)]
    by_cases e : x=y
    · subst y
      simp only [true_and,Matrix.one_apply_eq]
      have hc := congrArg (fun r : ℝ => (r:ℂ)) (mass x)
      simpa only [Complex.ofReal_sum, Complex.ofReal_one, Complex.ofReal_ofNat,
        apply_ite (fun r : ℝ => (r:ℂ)),Complex.ofReal_zero] using hc
    · simp [e,Matrix.one_apply_ne]

def bsTableErasureMask (j : Fin 3) (x : Fin 2) : Bool := j=0 ∨ j.val=x.val+1
def bsTableErasureOutput (j : Fin 3) (x : Fin 2) : Fin 3 := if j=0 then ⟨x.val,by omega⟩ else 2

noncomputable def bsTableErasureHalf : BsChannel 2 3 :=
  bsTableBasisChannel (fun _ => Real.sqrt (1/2)) bsTableErasureMask bsTableErasureOutput
    (by decide) (by
      intro x
      have hw : Real.sqrt (1/2)^2=(1/2:ℝ) := Real.sq_sqrt (by norm_num)
      simp_rw [hw]
      fin_cases x <;> norm_num [Fin.sum_univ_succ,bsTableErasureMask])

def bsTableDepolMask (j : Fin 5) (x : Fin 2) : Bool := j=0 ∨ (j.val-1)%2=x.val
def bsTableDepolOutput (j : Fin 5) (x : Fin 2) : Fin 2 := if j=0 then x else ⟨(j.val-1)/2,by omega⟩

noncomputable def bsTableDepolarizeTwoThirds : BsChannel 2 2 :=
  bsTableBasisChannel (fun _ => Real.sqrt (1/3)) bsTableDepolMask bsTableDepolOutput
    (by decide) (by
      intro x
      have hw : Real.sqrt (1/3)^2=(1/3:ℝ) := Real.sq_sqrt (by norm_num)
      simp_rw [hw]
      fin_cases x <;> norm_num [Fin.sum_univ_succ,bsTableDepolMask])

def bsTableDephaseMask (j x : Fin 2) : Bool := j=x

noncomputable def bsTableDephase : BsChannel 2 2 :=
  bsTableBasisChannel (fun _ => 1) bsTableDephaseMask (fun _ x => x)
    (by decide) (by intro x; fin_cases x <;> norm_num [Fin.sum_univ_succ,bsTableDephaseMask])

def bsTableSwitchMask (j x : Fin 8) : Bool :=
  if j.val<4 then x=j else 4≤x.val ∧ (x.val-4)%2=(j.val-4)%2

def bsTableSwitchOutput (literalSelector : Bool) (j x : Fin 8) : Fin 4 :=
  if hj : j.val<4 then ⟨j.val,hj⟩ else
    ⟨2*(if literalSelector then 1 else (x.val-4)/2)+(j.val-4)/2,by
      cases literalSelector <;> simp <;> omega⟩

noncomputable def bsTableSwitchWeight (j : Fin 8) : ℝ := if j.val<4 then 1 else Real.sqrt (1/2)

noncomputable def bsTableSwitch : BsChannel 8 4 :=
  bsTableBasisChannel bsTableSwitchWeight bsTableSwitchMask (bsTableSwitchOutput false)
    (by decide) (by
      intro x
      have hw : Real.sqrt (1/2)^2=(1/2:ℝ) := Real.sq_sqrt (by norm_num)
      fin_cases x <;> norm_num [Fin.sum_univ_succ,bsTableSwitchWeight,bsTableSwitchMask,hw])

/- If 'the first qubit' means the already measured control, the second branch
   discards both data qubits and prepares |1><1| tensor I/2. -/
def bsTableLiteralMask (j : Fin 12) (x : Fin 8) : Bool :=
  if j.val<4 then x.val=j.val else x.val=4+(j.val-4)%4

def bsTableLiteralOutput (j : Fin 12) (_ : Fin 8) : Fin 4 :=
  if hj : j.val<4 then ⟨j.val,hj⟩ else ⟨2+(j.val-4)/4,by omega⟩

noncomputable def bsTableSwitchLiteral : BsChannel 8 4 :=
  bsTableBasisChannel (fun j : Fin 12 => if j.val<4 then 1 else Real.sqrt (1/2))
    bsTableLiteralMask bsTableLiteralOutput (by decide) (by
      intro x
      have hw : Real.sqrt (1/2)^2=(1/2:ℝ) := Real.sq_sqrt (by norm_num)
      fin_cases x <;> norm_num [Fin.sum_univ_succ,bsTableLiteralMask,hw])

open scoped ENNReal

def bsTableApplyEncoder {I O : Type} [Fintype I] [Fintype O] [DecidableEq I]
    (K : BsFiniteEncoder I O) (ρ : Matrix I I ℂ) : Matrix O O ℂ :=
  ∑ j, K.operators j * ρ * (K.operators j)ᴴ

def bsTableNormOne {m : ℕ} (v : Fin (2^m) → ℂ) : Prop := ∑ i, Complex.normSq (v i)=1

def bsTablePass {I : Type} [Fintype I] (v : I → ℂ) (ρ : Matrix I I ℂ) : ℝ :=
  ((bsPureDensity v * ρ).trace).re

def bsTableBlockCode {d out : ℕ} (N : BsChannel d out) (boolean : Bool)
    (n m : ℕ) (ε : ℝ) : Prop :=
  ∃ (A : BsFiniteEncoder (Fin (2^m)) (Fin n → Fin d))
    (B : BsFiniteEncoder (Fin n → Fin out) (Fin (2^m))),
    ∀ v : Fin (2^m) → ℂ,
      (if boolean then ∃ x : Fin (2^m), v=Pi.single x 1 else bsTableNormOne v) →
      1-ε < bsTablePass v (bsTableApplyEncoder B (bsKrausApplyPower N n
        (bsTableApplyEncoder A (bsPureDensity v))))

structure BsTableInstrument (d out branches : ℕ) where
  count : ℕ
  operators : Fin branches → Fin count → Matrix (Fin out) (Fin d) ℂ
  complete : ∑ b, ∑ j, (operators b j)ᴴ * operators b j=1

inductive BsTableAdaptive {d out : ℕ} (N : BsChannel d out) (target : ℕ) : ℕ → ℕ → ℕ → Type
  | finish {a b : ℕ} (decode : BsFiniteEncoder (Fin b) (Fin target)) : BsTableAdaptive N target a b 0
  | oneWay {a n : ℕ} (encode : BsFiniteEncoder (Fin a) (Fin n → Fin d))
      (decode : BsFiniteEncoder (Fin n → Fin out) (Fin target)) : BsTableAdaptive N target a 1 n
  | alice {a a' b branches n : ℕ} (K : BsTableInstrument a a' branches)
      (next : Fin branches → BsTableAdaptive N target a' b n) : BsTableAdaptive N target a b n
  | bob {a b b' branches n : ℕ} (K : BsTableInstrument b b' branches)
      (next : Fin branches → BsTableAdaptive N target a b' n) : BsTableAdaptive N target a b n
  | channel {a a' b n : ℕ} (layout : Fin a ≃ Fin a' × Fin d)
      (receive : Fin (out*b) ≃ Fin out × Fin b)
      (next : BsTableAdaptive N target a' (out*b) n) : BsTableAdaptive N target a b (n+1)

def bsTableSendKraus {a a' b d out : ℕ} (N : BsChannel d out) (j : Fin N.count)
    (layout : Fin a ≃ Fin a' × Fin d) (receive : Fin (out*b) ≃ Fin out × Fin b) :
    Matrix (Fin a' × Fin (out*b)) (Fin a × Fin b) ℂ := fun z x =>
      if z.1=(layout x.1).1 ∧ (receive z.2).2=x.2 then
        N.operators j (receive z.2).1 (layout x.1).2 else 0

def bsTableEvalAdaptive {d out target a b n : ℕ} {N : BsChannel d out}
    (program : BsTableAdaptive N target a b n) (ρ : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) :
    Matrix (Fin target) (Fin target) ℂ :=
  match program with
  | .finish decode => bsTableApplyEncoder decode (fun i j => ∑ x, ρ (x,i) (x,j))
  | .oneWay encode decode => bsTableApplyEncoder decode (bsKrausApplyPower N _
      (bsTableApplyEncoder encode (fun i j => ρ (i,0) (j,0))))
  | .alice K next => ∑ s, bsTableEvalAdaptive (next s)
      (∑ j, bsKronecker (K.operators s j) (1 : Matrix (Fin b) (Fin b) ℂ) * ρ *
        (bsKronecker (K.operators s j) (1 : Matrix (Fin b) (Fin b) ℂ))ᴴ)
  | .bob K next => ∑ s, bsTableEvalAdaptive (next s)
      (∑ j, bsKronecker (1 : Matrix (Fin a) (Fin a) ℂ) (K.operators s j) * ρ *
        (bsKronecker (1 : Matrix (Fin a) (Fin a) ℂ) (K.operators s j))ᴴ)
  | .channel layout receive next => bsTableEvalAdaptive next
      (∑ j, bsTableSendKraus N j layout receive * ρ * (bsTableSendKraus N j layout receive)ᴴ)
termination_by structural program

def bsTableQ2BlockCode {d out : ℕ} (N : BsChannel d out) (n m : ℕ) (ε : ℝ) : Prop :=
  ∃ P : BsTableAdaptive N (2^m) (2^m) 1 n,
    ∀ v : Fin (2^m) → ℂ, bsTableNormOne v →
      1-ε < bsTablePass v (bsTableEvalAdaptive P
        (bsKronecker (bsPureDensity v) (1 : Matrix (Fin 1) (Fin 1) ℂ)))

def bsTableRates (block : ℕ → ℕ → ℝ → Prop) : Set ℝ :=
  {r | 0≤r ∧ ∀ ε η : ℝ, 0<ε → 0<η → ∀ L : ℕ,
    ∃ n m : ℕ, L≤n ∧ 0<n ∧ block n m ε ∧ r-η<(m:ℝ)/(n:ℝ)}

def bsTableCEBlockCode {d out : ℕ} (N : BsChannel d out) (n m : ℕ) (ε : ℝ) : Prop :=
  bsTableBlockCode N true n m ε ∨ bsEPRCode N n m ε

noncomputable def bsTableCapacity (block : ℕ → ℕ → ℝ → Prop) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' bsTableRates block)

noncomputable def bsTableQ {d out : ℕ} (N : BsChannel d out) : ℝ≥0∞ :=
  bsTableCapacity (bsTableBlockCode N false)
noncomputable def bsTableQ2 {d out : ℕ} (N : BsChannel d out) : ℝ≥0∞ :=
  bsTableCapacity (bsTableQ2BlockCode N)
noncomputable def bsTableC {d out : ℕ} (N : BsChannel d out) : ℝ≥0∞ :=
  bsTableCapacity (bsTableBlockCode N true)
noncomputable def bsTableCE {d out : ℕ} (N : BsChannel d out) : ℝ≥0∞ :=
  bsTableCapacity (bsTableCEBlockCode N)

def bsTableRoundFour (display actual : ℝ) : Prop :=
  display-(1/20000:ℝ) ≤ actual ∧ actual < display+(1/20000:ℝ)

def bsTableIdentityPrinted : Prop :=
  let N := bsIdentityChannel 2
  bsTableQ N=1 ∧ bsTableQ2 N=1 ∧ bsTableC N=1 ∧ bsTableCE N=2

def bsTableErasurePrinted : Prop :=
  let N := bsTableErasureHalf
  bsTableQ N=0 ∧ bsTableQ2 N=(1/2) ∧ bsTableC N=(1/2) ∧ bsTableCE N=1

def bsTableDepolarizingPrinted : Prop :=
  let N := bsTableDepolarizeTwoThirds
  bsTableQ N=0 ∧ bsTableQ2 N=0 ∧
    bsTableRoundFour (817/10000) (bsTableC N).toReal ∧ bsTableRoundFour (2075/10000) (bsTableCE N).toReal

def bsTableDephasingPrinted : Prop :=
  let N := bsTableDephase
  bsTableQ N=0 ∧ bsTableQ2 N=0 ∧ bsTableC N=1 ∧ bsTableCE N=1

def bsTableCapacityValuesPrinted : Prop :=
  bsTableIdentityPrinted ∧ bsTableErasurePrinted ∧ bsTableDepolarizingPrinted ∧ bsTableDephasingPrinted

def bsTableSwitchPrinted : Prop :=
  let N := bsTableSwitch
  bsTableQ N=1 ∧ bsTableQ2 N=1 ∧ bsTableC N=2 ∧ bsTableCE N=2

def bsTableSwitchLiteralCapacityReading : Prop :=
  let N := bsTableSwitchLiteral
  bsTableQ N=1 ∧ bsTableQ2 N=1 ∧ bsTableC N=2 ∧ bsTableCE N=2

theorem bsTableBooleanNormalized {m : ℕ} (x : Fin (2^m)) :
    bsTableNormOne (Pi.single x (1:ℂ)) := by
  unfold bsTableNormOne
  rw [Finset.sum_eq_single x]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp
  · simp

theorem bsTableBlockCOfQ {d out n m : ℕ} (N : BsChannel d out) (ε : ℝ)
    (h : bsTableBlockCode N false n m ε) : bsTableBlockCode N true n m ε := by
  obtain ⟨A,B,h⟩ := h
  refine ⟨A,B,fun v hv => ?_⟩
  obtain ⟨x,rfl⟩ := hv
  exact h _ (bsTableBooleanNormalized x)

theorem bsTableBlockQ2OfQ {d out n m : ℕ} (N : BsChannel d out) (ε : ℝ)
    (h : bsTableBlockCode N false n m ε) : bsTableQ2BlockCode N n m ε := by
  obtain ⟨A,B,h⟩ := h
  refine ⟨.oneWay A B,fun v hv => ?_⟩
  have hl : (fun i j : Fin (2^m) =>
      (bsKronecker (bsPureDensity v) (1 : Matrix (Fin 1) (Fin 1) ℂ)) (i,0) (j,0)) = bsPureDensity v := by
    funext i j
    simp [bsKronecker]
  simpa only [bsTableEvalAdaptive,hl] using h v hv

theorem bsTableRateMonotone {f g : ℕ → ℕ → ℝ → Prop}
    (h : ∀ n m ε, f n m ε → g n m ε) : bsTableRates f ⊆ bsTableRates g := by
  intro r hr
  rcases hr with ⟨hn,hr⟩
  refine ⟨hn,fun ε η he hη L => ?_⟩
  obtain ⟨n,m,hL,hpos,hcode,hrate⟩ := hr ε η he hη L
  exact ⟨n,m,hL,hpos,h n m ε hcode,hrate⟩

theorem bsTableCapacityMonotone {f g : ℕ → ℕ → ℝ → Prop}
    (h : ∀ n m ε, f n m ε → g n m ε) : bsTableCapacity f ≤ bsTableCapacity g :=
  sSup_le_sSup (Set.image_mono (bsTableRateMonotone h))

def bsTablePrintedResourceOrders : Prop :=
  ∀ (d out : ℕ) (N : BsChannel d out),
    bsTableQ N≤bsTableC N ∧ bsTableC N≤bsTableCE N ∧ bsTableQ N≤bsTableQ2 N

theorem bsProveTablePrintedResourceOrders : bsTablePrintedResourceOrders := by
  intro d out N
  exact ⟨bsTableCapacityMonotone fun _ _ ε h => bsTableBlockCOfQ N ε h,
    bsTableCapacityMonotone fun _ _ _ h => Or.inl h,
    bsTableCapacityMonotone fun _ _ ε h => bsTableBlockQ2OfQ N ε h⟩

noncomputable def shannonLimitLog2 (x : ℝ) : ℝ := Real.log x / Real.log 2

theorem shannonAffineSignalLimit (N : ℕ → ℝ) (hN : Tendsto N atTop atTop) (a b c d : ℝ)
    (hc : c ≠ 0) (hlog : 1+a/c ≠ 0) :
    Tendsto (fun n => shannonLimitLog2 (1+(a*N n+b)/(c*N n+d))) atTop
      (𝓝 (shannonLimitLog2 (1+a/c))) := by
  have hi : Tendsto (fun n => (N n)⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero.comp hN
  have ha : Tendsto (fun n => a + b*(N n)⁻¹) atTop (𝓝 a) := by simpa using (hi.const_mul b).const_add a
  have hd : Tendsto (fun n => c + d*(N n)⁻¹) atTop (𝓝 c) := by simpa using (hi.const_mul d).const_add c
  have hR : Tendsto (fun n => (a*N n+b)/(c*N n+d)) atTop (𝓝 (a/c)) := by
    apply (ha.div hd hc).congr'
    filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    have hScale (u v : ℝ) : u + v * (N n)⁻¹ = (u*N n+v)/(N n) := by
      field_simp [hn.ne']
    change (a + b * (N n)⁻¹) / (c + d * (N n)⁻¹) = (a*N n+b)/(c*N n+d)
    rw [hScale a b, hScale c d, div_div_div_cancel_right₀ hn.ne']
  have hlogT := (Real.continuousAt_log hlog).tendsto.comp (hR.const_add 1)
  exact hlogT.div_const _

def shannonPrintedGaussianBoundsClassicalLimit : Prop :=
  ∀ (k s : ℝ), 0 < k → 0 < s → ∀ (N S : ℕ → ℝ), Tendsto N atTop atTop → (∀ n, S n = s*N n) →
    Tendsto (fun n => shannonLimitLog2 (1+k^2*S n/(N n+1))) atTop (𝓝 (shannonLimitLog2 (1+k^2*s))) ∧
    Tendsto (fun n => shannonLimitLog2 (1+(S n+1)/(N n/k^2-1))) atTop (𝓝 (shannonLimitLog2 (1+k^2*s))) ∧
    Tendsto (fun n => shannonLimitLog2 (1+S n/(N n/k^2+1))) atTop (𝓝 (shannonLimitLog2 (1+k^2*s))) ∧
    Tendsto (fun n => shannonLimitLog2 (1+k^2*(S n+1)/(N n-1))) atTop (𝓝 (shannonLimitLog2 (1+k^2*s)))

set_option maxHeartbeats 800000 in
theorem shannonProveGaussianBoundsClassicalLimit : shannonPrintedGaussianBoundsClassicalLimit := by
  intro k s hk hs N S hN hS
  have hk2 : 0 < k^2 := by positivity
  have hP : 1+k^2*s ≠ 0 := by positivity
  have hDiv : s / (k^2)⁻¹ = k^2*s := by rw [div_inv_eq_mul, mul_comm]
  have hNDiv (n : ℕ) : N n/k^2 = (k^2)⁻¹*N n := by rw [div_eq_mul_inv, mul_comm]
  have hP₁ : 1 + k^2*s / 1 ≠ 0 := by rw [div_one]; exact hP
  have hP₂ : 1 + s / (k^2)⁻¹ ≠ 0 := by rw [hDiv]; exact hP
  have hA := shannonAffineSignalLimit N hN (k^2*s) 0 1 1 one_ne_zero hP₁
  have hB := shannonAffineSignalLimit N hN s 1 (k^2)⁻¹ (-1) (inv_ne_zero hk2.ne') hP₂
  have hC := shannonAffineSignalLimit N hN s 0 (k^2)⁻¹ 1 (inv_ne_zero hk2.ne') hP₂
  have hD := shannonAffineSignalLimit N hN (k^2*s) (k^2) 1 (-1) one_ne_zero hP₁
  rw [hDiv] at hB hC
  simp only [div_one] at hA hD
  refine ⟨hA.congr (fun n => ?_), hB.congr (fun n => ?_), hC.congr (fun n => ?_), hD.congr (fun n => ?_)⟩
  · simp only [hS n, one_mul, add_zero, mul_assoc]
  · simp only [hS n, hNDiv n, sub_eq_add_neg]
  · simp only [hS n, hNDiv n, add_zero]
  · simp only [hS n, one_mul, sub_eq_add_neg, mul_add, mul_one, mul_assoc]

def bsPrintedDampingKrausNormalization : Prop := ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
  (bsDampingKrausOne p).conjTranspose * bsDampingKrausOne p +
    (bsDampingKrausTwo p).conjTranspose * bsDampingKrausTwo p = 1

theorem bsProvePrintedDampingKrausNormalization : bsPrintedDampingKrausNormalization :=
  bsDampingPrintedKrausComplete

def bsPrintedDampingPureSignals : Prop := ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ positive : Bool,
  ∃ ψ : Fin 2 → ℂ, (∑ i, ψ i*star (ψ i)) = 1 ∧ bsDampingPlusMinusDensity x positive = bsPureDensity ψ

theorem bsProvePrintedDampingPureSignals : bsPrintedDampingPureSignals := bsDampingPrintedPureSignals

def bsPrintedQ2ClassicalConjecture : Prop :=
  ∀ d out : ℕ, 0 < d → 0 < out → ∀ N : BsChannel d out, bsTableQ2 N ≤ bsTableC N

noncomputable def shannonBSC (p : ℝ) (hp : 0 ≤ p) (h₁ : p ≤ 1) : ShannonDMC 2 2 where
  entry x y := if x = y then 1-p else p
  nonnegative x y := by split; exact sub_nonneg.mpr h₁; exact hp
  row_sum x := by fin_cases x <;> simp [Fin.sum_univ_two]

theorem shannonEntropyOfBinary (q : Fin 2 → ℝ) (hq : ∑ x, q x = 1) :
    shannonEntropy q = Real.binEntropy (q 1) / Real.log 2 := by
  rw [Fin.sum_univ_two] at hq
  have hq₀ : q 0 = 1-q 1 := by linarith
  rw [shannonEntropy, Fin.sum_univ_two, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hq₀, add_comm]

theorem shannonBSCRowEntropy (p : ℝ) (hp : 0 ≤ p) (h₁ : p ≤ 1) (x : Fin 2) :
    shannonEntropy ((shannonBSC p hp h₁).entry x) = Real.binEntropy p / Real.log 2 := by
  unfold shannonEntropy
  rw [Fin.sum_univ_two, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  fin_cases x <;> simp [shannonBSC, add_comm]

theorem shannonBSCInfoBound (p : ℝ) (hp : 0 ≤ p) (h₁ : p ≤ 1) (q : Fin 2 → ℝ)
    (hq : shannonProbability q) :
    shannonDMCInfo (shannonBSC p hp h₁) q ≤ 1 - Real.binEntropy p / Real.log 2 := by
  let v := fun y => ∑ x, q x * (shannonBSC p hp h₁).entry x y
  have hs : ∑ y, v y = 1 := by
    unfold v
    rw [Finset.sum_comm]
    simp only [←Finset.mul_sum, (shannonBSC p hp h₁).row_sum, mul_one, hq.2]
  have hOut : shannonEntropy v ≤ 1 := by
    rw [shannonEntropyOfBinary _ hs]
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
    simpa using (Real.binEntropy_le_log_two : Real.binEntropy (v 1) ≤ Real.log 2)
  unfold shannonDMCInfo
  change shannonEntropy v - _ ≤ _
  simp only [shannonBSCRowEntropy, ←Finset.sum_mul, hq.2, one_mul]
  exact sub_le_sub_right hOut _

theorem shannonBSCUniformHits (p : ℝ) (hp : 0 ≤ p) (h₁ : p ≤ 1) :
    shannonDMCInfo (shannonBSC p hp h₁) (fun _ => 1/2) = 1 - Real.binEntropy p / Real.log 2 := by
  let v := fun y => ∑ x, (1/2:ℝ) * (shannonBSC p hp h₁).entry x y
  have hv (y : Fin 2) : v y = 1/2 := by
    fin_cases y <;> simp [v, Fin.sum_univ_two, shannonBSC] <;> ring
  have hs : ∑ y, v y = 1 := by simp [hv]
  have hLog : Real.log (2:ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hOut : shannonEntropy v = 1 := by
    rw [shannonEntropyOfBinary _ hs, hv, show (1/2:ℝ) = 2⁻¹ by ring,
      Real.binEntropy_eq_log_two.mpr rfl, div_self hLog]
  unfold shannonDMCInfo
  change shannonEntropy v - _ = _
  rw [hOut]
  simp only [shannonBSCRowEntropy, ←Finset.sum_mul, Fin.sum_univ_two]
  ring

def shannonPrintedBSCCapacity : Prop := ∀ p : ℝ, ∀ hp : 0 ≤ p, ∀ h₁ : p ≤ 1,
  shannonDMCCapacity (shannonBSC p hp h₁) = 1 - Real.binEntropy p / Real.log 2

theorem shannonProvePrintedBSCCapacity : shannonPrintedBSCCapacity := by
  intro p hp h₁
  let C := 1 - Real.binEntropy p / Real.log 2
  have hMax : IsGreatest {v | ∃ q, shannonProbability q ∧ v = shannonDMCInfo (shannonBSC p hp h₁) q} C := by
    constructor
    · refine ⟨fun _ => 1/2, ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩, ?_⟩
      exact (shannonBSCUniformHits p hp h₁).symm
    · rintro z ⟨q,hq,rfl⟩
      exact shannonBSCInfoBound p hp h₁ q hq
  exact hMax.csSup_eq

def bsPrintedKrausCountSquare : Prop :=
  ∀ d out : ℕ, 0 < d → 0 < out → ∀ N : BsChannel d out,
    ∃ K : BsChannel d out, K.count ≤ d^2 ∧ ∀ ρ, bsKrausApply K ρ = bsKrausApply N ρ

theorem bsUniformReplacementSingleUse (i j : Fin 2) :
    bsKrausApply bsUniformReplacementChannel 1 i j = if i=j then (1/2 : ℂ) else 0 := by
  change (∑ c : Fin 2, bsReplacementKrausOp c * (1 : Matrix (Fin 1) (Fin 1) ℂ) *
    (bsReplacementKrausOp c).conjTranspose) i j = _
  fin_cases i <;> fin_cases j <;>
  norm_num [bsReplacementKrausOp,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.sum_apply,
    Fin.sum_univ_two, Fin.sum_univ_one, bsReplacementAmplitudeStar, bsReplacementAmplitudeSquare]
  all_goals
    change bsReplacementAmplitude * star bsReplacementAmplitude = (1/2 : ℂ)
    rw [bsReplacementAmplitudeStar, bsReplacementAmplitudeSquare]

theorem bsRefutePrintedKrausCountSquare : ¬bsPrintedKrausCountSquare := by
  intro h
  obtain ⟨K, hc, hEq⟩ := h 1 2 (by decide) (by decide) bsUniformReplacementChannel
  have hn : 0 < K.count := by
    by_contra! hz
    letI : IsEmpty (Fin K.count) := ⟨fun x => by have hh := x.isLt; omega⟩
    have hComplete := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) K.complete
    simp [Finset.sum_of_isEmpty] at hComplete
  let k : Fin K.count := ⟨0,hn⟩
  letI : Unique (Fin K.count) := ⟨⟨k⟩, fun j => Fin.ext (by have hj := j.isLt; simp at hc; omega)⟩
  have hkDefault : (default : Fin K.count) = k := Subsingleton.elim _ _
  have hSingle (i j : Fin 2) :
      K.operators k i 0 * star (K.operators k j 0) = if i=j then (1/2 : ℂ) else 0 := by
    have he := congrFun (congrFun (hEq (1 : Matrix (Fin 1) (Fin 1) ℂ)) i) j
    rw [bsUniformReplacementSingleUse] at he
    simpa [bsKrausApply, Fintype.sum_unique, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_one, hkDefault] using he
  have h00 := hSingle 0 0
  have h11 := hSingle 1 1
  have h01 := hSingle 0 1
  simp at h00 h11 h01
  have h0 : K.operators k 0 0 ≠ 0 := by intro hz; rw [hz,zero_mul] at h00; norm_num at h00
  have h1 : K.operators k 1 0 ≠ 0 := by intro hz; rw [hz,zero_mul] at h11; norm_num at h11
  exact h01.elim h0 h1

def bsNumberBasisChange {out : ℕ} (U : Matrix (Fin out) (Fin out) ℂ) (n : ℕ) :
    Matrix (Fin n → Fin out) (Fin n → Fin out) ℂ := fun x y => ∏ i, U (x i) (y i)

def bsFlattenCompressionWord {m n out : ℕ} (y : Fin m → Fin n → Fin out) : Fin (m*n) → Fin out :=
  fun i => y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

noncomputable def bsCompressionProjectionMass {out n : ℕ}
    (p : Fin out → ℝ) (δ : ℝ) (Q : Matrix (Fin n → Fin out) (Fin n → Fin out) ℂ) (m : ℕ) : ℝ :=
  ∑ y : Fin m → Fin n → Fin out,
    if bsFlattenCompressionWord y∈bsSupportedFrequencyWindow p (m*n) δ
    then ∏ i, (Q (y i) (y i)).re else 0

def bsPositiveSpectralExtrema {out : ℕ} (p : Fin out → ℝ) (m M : ℝ) : Prop :=
  0<m ∧ (∃ i, p i=m) ∧ (∃ j, p j=M) ∧ ∀ i, 0<p i → m≤p i ∧ p i≤M

/- Eq. (40) concerns repeated outputs of one n-block state. Its projection premise
uses the output subspace specified in prose. Eq. (39)'s printed mismatched
projector is retained separately as a source gap. The expression between the
two inequalities of Eq. (40) is dimension, with no logarithm. -/
def bsPrintedFiniteDimensionBound : Prop :=
  ∀ (d out n : ℕ), 0<d → 0<out → 0<n →
    ∀ (N : BsChannel d out) (p : Fin d → ℝ) (ω : Fin out → ℝ)
      (U : Matrix (Fin out) (Fin out) ℂ) (δ₁ δ₂ wmin wmax : ℝ),
      bsProbability p → bsProbability ω → Uᴴ*U=1 → U*Uᴴ=1 →
      bsKrausApply N (bsDiagonalDensity p)=U*bsDiagonalDensity ω*Uᴴ →
      bsPositiveSpectralExtrema ω wmin wmax → 0<δ₁ → 0<δ₂ → δ₂=(d+1:ℕ)*δ₁ →
      (bsSupportedFrequencyWindow p n δ₁).Nonempty →
      let Q := bsKrausApplyPower N n (bsNormalizedFrequencyProjector p n δ₁)
      let W := bsNumberBasisChange U n
      (∀ ε : ℝ, 0<ε → ∀ᶠ m in atTop, 1-ε≤bsCompressionProjectionMass ω δ₂ (Wᴴ*Q*W) m) →
      ∃ L : ℝ, bsVonNeumannEntropy Q≤L ∧
        Tendsto (fun m : ℕ => ((bsSupportedFrequencyWindow ω (m*n) δ₂).card:ℝ)/(m:ℝ)) atTop (𝓝 L) ∧
        L≤(n:ℝ)*(bsVonNeumannEntropy (bsKrausApply N (bsDiagonalDensity p)) +
          δ₂*out*bsLogTwo (wmax/wmin))

lemma bsNumberBasisChangeIdentity {out : ℕ} (n : ℕ) :
    bsNumberBasisChange (1 : Matrix (Fin out) (Fin out) ℂ) n=1 := by
  classical
  ext x y
  by_cases he : x=y
  · subst y
    simp [bsNumberBasisChange]
  · obtain ⟨i,hne⟩ : ∃ i, x i≠y i := by
      by_contra! ha
      exact he (funext ha)
    rw [Matrix.one_apply_ne he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hne)

lemma bsIdentityChannelPowerActs {d n : ℕ} (A : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    bsKrausApplyPower (bsIdentityChannel d) n A=A := by
  have h (j : Fin n → Fin (bsIdentityChannel d).count) :
      bsTensorKrausOperator (bsIdentityChannel d) n j=1 := bsNumberBasisChangeIdentity n
  simp only [bsKrausApplyPower,h,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  change (∑ _ : Fin n → Fin 1, A) = A
  simp

lemma bsFrequencyCountLeLength {d n : ℕ} (x : Fin n → Fin d) (i : Fin d) :
    bsFrequencyCount x i≤n := by
  unfold bsFrequencyCount
  calc
    (∑ j, if x j=i then 1 else 0) ≤ ∑ _ : Fin n, (1:ℕ) :=
      Finset.sum_le_sum fun j _ => by split <;> omega
    _ = n := by simp

lemma bsUniformBinaryFullWindow (n : ℕ) (hn : 0<n) (width : ℝ) (hw : 1≤width) :
    bsSupportedFrequencyWindow (fun _ : Fin 2 => (1/2:ℝ)) n width=Finset.univ := by
  ext x
  simp only [bsSupportedFrequencyWindow,Finset.mem_filter,Finset.mem_univ,true_and,one_div,
    inv_eq_zero,OfNat.ofNat_ne_zero,if_false,iff_true]
  intro j
  have hcount : (bsFrequencyCount x j:ℝ)≤n := by exact_mod_cast bsFrequencyCountLeLength x j
  have hcount' : 0≤(bsFrequencyCount x j:ℝ) := Nat.cast_nonneg _
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hwidth : (n:ℝ)≤width*n := by nlinarith [mul_nonneg (sub_nonneg.mpr hw) hn'.le]
  apply abs_lt.mpr
  constructor <;> nlinarith

lemma bsUniformCompressionStateTrace (n : ℕ) (hn : 0<n) :
    (∑ i : Fin n → Fin 2,
        (bsNormalizedFrequencyProjector (fun _ : Fin 2 => (1/2:ℝ)) n 1 i i).re)=1 := by
  unfold bsNormalizedFrequencyProjector
  rw [bsUniformBinaryFullWindow n hn 1 le_rfl]
  simp only [Matrix.diagonal_apply_eq,Finset.mem_univ,ite_true,Finset.card_univ]
  let D := Fintype.card (Fin n → Fin 2)
  have hD : (D:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hInv : ((D:ℂ)⁻¹).re=(D:ℝ)⁻¹ := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.ofReal_re]
  change (∑ _ : Fin n → Fin 2, ((D:ℂ)⁻¹).re)=1
  rw [hInv,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  exact mul_inv_cancel₀ hD

lemma bsUniformCompressionProjectionMass (n m : ℕ) (hn : 0<n) (hm : 0<m) (δ : ℝ) (hd : 1≤δ) :
    bsCompressionProjectionMass (fun _ : Fin 2 => (1/2:ℝ)) δ
      (bsNormalizedFrequencyProjector (fun _ : Fin 2 => (1/2:ℝ)) n 1) m=1 := by
  unfold bsCompressionProjectionMass
  rw [bsUniformBinaryFullWindow (m*n) (Nat.mul_pos hm hn) δ hd]
  simp only [Finset.mem_univ,ite_true]
  let w : (Fin n → Fin 2) → ℝ := fun x =>
    (bsNormalizedFrequencyProjector (fun _ : Fin 2 => (1/2:ℝ)) n 1 x x).re
  change (∑ x : Fin m → (Fin n → Fin 2), ∏ i, w (x i))=1
  calc
    (∑ x : Fin m → (Fin n → Fin 2), ∏ i, w (x i)) = ∏ _ : Fin m, ∑ x, w x :=
      (Fintype.prod_sum (fun (_ : Fin m) x => w x)).symm
    _ = 1 := by
      rw [show (∑ x, w x)=1 from bsUniformCompressionStateTrace n hn]
      simp

theorem bsRefutePrintedFiniteDimensionBound : ¬bsPrintedFiniteDimensionBound := by
  intro h
  let p : Fin 2 → ℝ := fun _ => 1/2
  have hp : bsProbability p := by norm_num [bsProbability,p,Fin.sum_univ_two]
  have hD : bsKrausApply (bsIdentityChannel 2) (bsDiagonalDensity p)=
      (1 : Matrix (Fin 2) (Fin 2) ℂ)*bsDiagonalDensity p*(1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    simp [bsApplyIdentity]
  have he : bsPositiveSpectralExtrema p (1/2) (1/2) := by
    refine ⟨by norm_num, ⟨0,rfl⟩, ⟨0,rfl⟩, ?_⟩
    intro i _
    exact ⟨le_rfl,le_rfl⟩
  have hw : (bsSupportedFrequencyWindow p 2 1).Nonempty := by
    rw [show p=(fun _ : Fin 2 => (1/2:ℝ)) by rfl, bsUniformBinaryFullWindow 2 (by decide) 1 le_rfl]
    exact ⟨fun _ => 0,Finset.mem_univ _⟩
  have hm (ε : ℝ) (hε : 0<ε) : ∀ᶠ m in atTop,
      1-ε≤bsCompressionProjectionMass p 3
        ((bsNumberBasisChange (1 : Matrix (Fin 2) (Fin 2) ℂ) 2)ᴴ *
           bsKrausApplyPower (bsIdentityChannel 2) 2 (bsNormalizedFrequencyProjector p 2 1) *
           bsNumberBasisChange (1 : Matrix (Fin 2) (Fin 2) ℂ) 2) m := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hmp
    rw [bsNumberBasisChangeIdentity,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
      bsIdentityChannelPowerActs,bsUniformCompressionProjectionMass 2 m (by decide) hmp 3 (by norm_num)]
    linarith
  obtain ⟨L,_,hL,_⟩ := h 2 2 2 (by decide) (by decide) (by decide)
    (bsIdentityChannel 2) p p 1 1 3 (1/2) (1/2) hp hp (by simp) (by simp) hD he
    (by norm_num) (by norm_num) (by norm_num) hw hm
  have hs (m : ℕ) : (bsSupportedFrequencyWindow p (m*2) 3).card=bsUniformBinaryDimension (m*2) 3 := by
    unfold bsUniformBinaryDimension bsFrequencyWindow bsSupportedFrequencyWindow
    simp [p]
  simp_rw [hs] at hL
  exact bsNoFinitePrintedBinaryCompressionDimensionLimit 2 (by decide) 3 L (by norm_num) hL

def claim_1 : Prop := bsPrintedTheorem1

def claim_2 : Prop := bsPrintedFirstLemma1

def claim_3 : Prop := bsPrintedRestatedLemma1

theorem refute_claim_3 : ¬ claim_3 := bsRefutePrintedRestatedLemma1

def claim_4 : Prop := bsPrintedLemma2

def claim_5 : Prop := bsPrintedLemma3

def claim_6 : Prop := shannonClassicalReversePrinted

def claim_7 : Prop := shannonEqualCapacityCorollaryPrinted

def claim_8 : Prop := shannonConstrainedReversePrinted

theorem refute_claim_8 : ¬ claim_8 := shannonRefuteConstrainedReversePrinted

def claim_9 : Prop := bsTableCapacityValuesPrinted

def claim_10 : Prop := bsPrintedGaussianOneModeCapacity

def claim_11 : Prop := bsPrintedDampingCapacityReduction

def claim_12 : Prop := bsPrintedQuantumReverseShannonConjecture

theorem refute_claim_12 : ¬ claim_12 := bsRefuteLiteralQuantumReverseShannonConjecture

def claim_13 : Prop := shannonTypeCountsPolynomialPrinted

theorem prove_claim_13 : claim_13 := shannonProveTypeCountsPolynomial

def claim_14 : Prop := shannonJointTypeTransitionPrinted

theorem prove_claim_14 : claim_14 := shannonProveJointTypeTransition

def claim_15 : Prop := shannonStrictTypeRatePrinted

theorem refute_claim_15 : ¬ claim_15 := shannonRefuteStrictTypeRate

def claim_16 : Prop := bsPrintedTwirlingEquation13

theorem refute_claim_16 : ¬ claim_16 := bsRefutePrintedTwirlingEquation13

def claim_17 : Prop := bsPrintedMixedFidelityIdenticalOne

theorem refute_claim_17 : ¬ claim_17 := bsRefutePrintedMixedFidelityIdenticalOne

def claim_18 : Prop := bsPrintedFiniteDimensionBound

theorem refute_claim_18 : ¬ claim_18 := bsRefutePrintedFiniteDimensionBound

def claim_19 : Prop := bsPrintedKrausCountSquare

theorem refute_claim_19 : ¬ claim_19 := bsRefutePrintedKrausCountSquare

def claim_20 : Prop := bsPrintedChernoffCentralWindow

theorem refute_claim_20 : ¬ claim_20 := bsRefutePrintedChernoffCentralWindow

def claim_22 : Prop := bsPrintedAmplifierGaussianBounds

theorem refute_claim_22 : ¬ claim_22 := bsRefutePrintedAmplifierGaussianBounds

def claim_23 : Prop := bsPrintedAttenuatorGaussianBounds

theorem refute_claim_23 : ¬ claim_23 := bsRefutePrintedAttenuatorGaussianBounds

def claim_24 : Prop := bsPrintedThermalStateNumberEntropy

theorem prove_claim_24 : claim_24 := bsProvePrintedThermalStateNumberEntropy

def claim_25 : Prop := bsPrintedSqueezedThermalMarginals

theorem prove_claim_25 : claim_25 := bsProvePrintedSqueezedThermalMarginals

def claim_26 : Prop := bsPrintedTeleportationUpperOptimizer

theorem prove_claim_26 : claim_26 := bsProvePrintedTeleportationUpperOptimizer

def claim_27 : Prop := bsPrintedDenseCodingLowerOptimizer

theorem prove_claim_27 : claim_27 := bsProvePrintedDenseCodingLowerOptimizer

def claim_28 : Prop := bsPrintedZeroSqueezingBoundReduction

theorem prove_claim_28 : claim_28 := bsProvePrintedZeroSqueezingBoundReduction

def claim_29 : Prop := shannonPrintedGaussianBoundsClassicalLimit

theorem prove_claim_29 : claim_29 := shannonProveGaussianBoundsClassicalLimit

def claim_30 : Prop := shannonPrintedBSCCapacity

theorem prove_claim_30 : claim_30 := shannonProvePrintedBSCCapacity

def claim_31 : Prop := bsPrintedDampingKrausNormalization

theorem prove_claim_31 : claim_31 := bsProvePrintedDampingKrausNormalization

def claim_32 : Prop := bsPrintedDampingPureSignals

theorem prove_claim_32 : claim_32 := bsProvePrintedDampingPureSignals

def claim_33 : Prop := bsPrintedDampingFixedStateAsymptotics

theorem prove_claim_33 : claim_33 := bsProvePrintedDampingFixedStateAsymptotics

def claim_34 : Prop := bsPrintedDampingMaximizerLimits

def claim_35 : Prop := bsTablePrintedResourceOrders

theorem prove_claim_35 : claim_35 := bsProveTablePrintedResourceOrders

def claim_36 : Prop := bsPrintedQ2ClassicalConjecture

def claim_37 : Prop := bsTableSwitchPrinted

end Audit.A3828
