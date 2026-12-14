import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s28

def OUpper (f g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    f n ≤ C * g n

def TildeOUpper (f g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    f n ≤ C * g n * Real.log (n + 2) ^ m

structure InterpolationData where
  N : ℕ
  S : ℕ
  K : ℕ
  R : ℕ
  beta : ℝ
  sigma : ℝ
  mu : ℝ
  delta : ℝ
  D : ℝ
  F : ℝ
  etaG : ℝ
  quadraticFunctions : Prop
  varianceBound : Prop
  smoothnessBound : Prop
  hessianSimilarityBound : Prop
  strongConvexityBound : Prop
  weakConvexityBound : Prop
  probabilities : ℕ → ℕ → ℝ
  iterateGradientNorm : ℕ → ℕ → ℝ
  expectedGradientNorm : ℝ → ℕ → ℝ
  selectedOutput : Prop

def ProbabilityWeights (data : InterpolationData) : Prop :=
  ∀ r k : ℕ,
    0 ≤ data.probabilities r k ∧
    (r > data.R ∨ data.K ≤ k → data.probabilities r k = 0) ∧
    (r ≤ data.R →
      Finset.sum (Finset.univ : Finset (Fin data.K))
        (fun k => data.probabilities r (k + 1)) = 1)

def SelectedByWeights (data : InterpolationData) (etaL : ℝ) : Prop :=
  ∀ r : ℕ, r ≤ data.R →
    data.expectedGradientNorm etaL r =
      Finset.sum (Finset.univ : Finset (Fin data.K))
        (fun k => data.probabilities r (k + 1) * data.iterateGradientNorm r (k + 1))

def StronglyConvexCase (data : InterpolationData) : Prop :=
  data.strongConvexityBound ∧
  data.mu > 0 ∧
  ∃ etaL : ℝ,
    etaL ≤ min (1 / (10 * data.beta))
      (min (1 / (22 * data.delta * data.K))
        (1 / (10 * data.mu * data.K))) ∧
    data.R ≥ max (20 * data.beta / data.mu)
      (max ((44 * data.delta * data.K + 20 * data.mu * data.K) / data.mu)
        (20 * data.K)) ∧
    TildeOUpper
      (fun r => data.expectedGradientNorm etaL r)
      (fun r =>
        data.beta * data.sigma ^ 2 / (data.mu * r * data.K * data.N) +
          data.mu * data.D ^ 2 *
            Real.exp (-(data.mu / (20 * data.beta + 44 * data.delta * data.K +
              20 * data.mu * data.K)) * r * data.K))

def GeneralConvexCase (data : InterpolationData) : Prop :=
  data.weakConvexityBound ∧
  ∃ etaL : ℝ,
    etaL ≤ min (1 / (10 * data.beta))
      (1 / (22 * data.delta * data.K)) ∧
    1 ≤ data.R ∧
    OUpper
      (fun r => data.expectedGradientNorm etaL r)
      (fun r =>
        data.sigma * Real.sqrt (data.beta * data.F) /
          Real.sqrt (r * data.K * data.N) +
        (data.beta + data.delta * data.K) * data.F / (r * data.K))

def claim_1 : Prop :=
  ∀ data : InterpolationData,
    data.etaG = 1 ∧
    data.S = data.N ∧
    data.quadraticFunctions ∧
    data.varianceBound ∧
    data.smoothnessBound ∧
    data.hessianSimilarityBound ∧
    ((StronglyConvexCase data ∧
        ProbabilityWeights data ∧
        ∃ etaL : ℝ, SelectedByWeights data etaL) ∨
      (GeneralConvexCase data ∧
        ProbabilityWeights data ∧
        ∃ etaL : ℝ, SelectedByWeights data etaL))

end Audit.A3673s28
