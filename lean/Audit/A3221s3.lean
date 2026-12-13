import Mathlib

set_option autoImplicit false

namespace Audit.A3221s3

structure BernoulliPMF (n : ℕ) where
  pmf : Fin n → ℝ
  nonnegative : ∀ i, 0 ≤ pmf i
  sum_one : ∑ i, pmf i = 1

structure BernoulliSampling (n : ℕ) where
  law : Finset (Fin n) → BernoulliPMF n
  inclusionProbability : ∀ i, (law {i}).pmf i = 0
  omissionProbability : ∀ i, (law ∅).pmf i = 0
  jointProbability : ∀ i j, (law {i, j}).pmf i = 0

structure GaussianOutputLaw (p : ℕ) where
  probability : (Fin p → ℝ) → ℝ
  nonnegative : ∀ x, 0 ≤ probability x

structure SampledGaussianMechanism (D : Type) (p n : ℕ) where
  outputLaw : D → Finset (Fin n) → GaussianOutputLaw p
  sampledSum : D → Finset (Fin n) → Fin p → ℝ
  alpha : ℝ → ℝ → ℕ → ℝ
  globalMaximumConvention : Prop

noncomputable def EuclideanNorm (p : ℕ) (x : Fin p → ℝ) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

def BigOThree
    (remainder : ℝ → ℝ → ℕ → ℝ)
    (scale : ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ q : ℝ, ∀ sigma : ℝ, ∀ lambda : ℕ,
      0 < q → 0 < sigma → 0 < lambda →
      remainder q sigma lambda ≤ C * scale q sigma lambda

def claim_1 : Prop :=
  ∀ (D : Type) (p n : ℕ) (f : D → Fin p → ℝ)
    (sigma q : ℝ) (sampling : BernoulliSampling n)
    (M : SampledGaussianMechanism D p n),
    (∀ x, EuclideanNorm p (f x) ≤ 1) →
    1 ≤ sigma →
    0 < q →
    q < 1 / (16 * sigma) →
    (∀ i, (sampling.law {i}).pmf i = q) →
    (∀ i j, i ≠ j →
      (sampling.law {i, j}).pmf i *
        (sampling.law {i, j}).pmf j = q ^ 2) →
    ∀ lambda : ℕ,
      0 < lambda →
      (lambda : ℝ) ≤ sigma ^ 2 * Real.log (1 / (q * sigma)) →
      (lambda : ℝ) ≤ sigma / (4 * q) →
      BigOThree
        (fun q' sigma' lambda' =>
          M.alpha q' sigma' lambda' -
            (q' ^ 2 * (lambda' : ℝ) * ((lambda' : ℝ) + 1)) /
              ((1 - q') * sigma' ^ 2))
        (fun q' sigma' lambda' =>
          q' ^ 3 * (lambda' : ℝ) ^ 3 / sigma' ^ 3)

end Audit.A3221s3
