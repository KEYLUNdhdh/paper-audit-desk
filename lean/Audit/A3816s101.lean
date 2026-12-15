import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s101

def IsSymmTensor (n : ℕ) (S : Fin n → Fin n → Fin n → ℝ) : Prop :=
  ∀ i j k, S i j k = S i k j ∧ S i j k = S j i k ∧ S i j k = S j k i ∧ S i j k = S k i j ∧ S i j k = S k j i

def IsRationalTensor (n : ℕ) (S : Fin n → Fin n → Fin n → ℝ) : Prop :=
  ∀ i j k, ∃ q : ℚ, S i j k = (q : ℝ)

noncomputable def l2Norm (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, (x i) ^ 2)

def trilinearForm (n : ℕ) (S : Fin n → Fin n → Fin n → ℝ) (u v w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, S i j k * u i * v j * w k

noncomputable def spectralNorm (n : ℕ) (S : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ u v w : Fin n → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ r = |trilinearForm n S u v w| / (l2Norm n u * l2Norm n v * l2Norm n w)}

noncomputable def largestSingularValue (n : ℕ) (S : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  sSup {sigma : ℝ | ∃ u v w : Fin n → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ (∀ i, (∑ j, ∑ k, S i j k * v j * w k) = sigma * u i) ∧ (∀ j, (∑ i, ∑ k, S i j k * u i * w k) = sigma * v j) ∧ (∀ k, (∑ i, ∑ j, S i j k * u i * v j) = sigma * w k)}

noncomputable def largestEigenvalue (n : ℕ) (S : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  sSup {lam : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ k, (∑ i, ∑ j, S i j k * x i * x j) = lam * x k}

def outerTensor (n : ℕ) (sigma : ℝ) (u v w : Fin n → ℝ) : Fin n → Fin n → Fin n → ℝ :=
  fun i j k => sigma * u i * v j * w k

noncomputable def frobDist (n : ℕ) (S T : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ∑ k, (S i j k - T i j k) ^ 2)

noncomputable def bestRankOneValue (n : ℕ) (S : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ sigma : ℝ, ∃ u v w : Fin n → ℝ, 0 ≤ sigma ∧ l2Norm n u = 1 ∧ l2Norm n v = 1 ∧ l2Norm n w = 1 ∧ d = frobDist n S (outerTensor n sigma u v w)}

noncomputable def bestSymmRankOneValue (n : ℕ) (S : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ lam : ℝ, ∃ v : Fin n → ℝ, 0 ≤ lam ∧ l2Norm n v = 1 ∧ d = frobDist n S (outerTensor n lam v v v)}

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ S : Fin n → Fin n → Fin n → ℝ, IsSymmTensor n S → IsRationalTensor n S →
    bestRankOneValue n S = bestSymmRankOneValue n S ∧
    spectralNorm n S = largestSingularValue n S ∧
    spectralNorm n S = largestEigenvalue n S ∧
    ∃ sigma : ℝ, 0 ≤ sigma ∧ sigma = spectralNorm n S ∧ sigma = largestSingularValue n S ∧ sigma = largestEigenvalue n S ∧
      (∃ u v w : Fin n → ℝ, l2Norm n u = 1 ∧ l2Norm n v = 1 ∧ l2Norm n w = 1 ∧ frobDist n S (outerTensor n sigma u v w) = bestRankOneValue n S) ∧
      (∃ v : Fin n → ℝ, l2Norm n v = 1 ∧ frobDist n S (outerTensor n sigma v v v) = bestSymmRankOneValue n S)

end Audit.A3816s101
