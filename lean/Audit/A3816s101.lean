import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s101

noncomputable def trilinearForm {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ)
    (x y z : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, A i j k * x i * y j * z k

noncomputable def l2NormR {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

noncomputable def spectralNorm222 {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  sSup {t : ℝ | ∃ x y z : Fin n → ℝ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
    t = |trilinearForm A x y z| / (l2NormR x * l2NormR y * l2NormR z)}

noncomputable def IsL2Eigenvalue {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ k, (∑ i, ∑ j, A i j k * x i * x j) = lam * x k

noncomputable def IsL2SingularValue {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) (sig : ℝ) : Prop :=
  ∃ u v w : Fin n → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
    (∀ i, (∑ j, ∑ k, A i j k * v j * w k) = sig * u i) ∧
    (∀ j, (∑ i, ∑ k, A i j k * u i * w k) = sig * v j) ∧
    (∀ k, (∑ i, ∑ j, A i j k * u i * v j) = sig * w k)

noncomputable def largestL2Eigenvalue {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  sSup {lam : ℝ | IsL2Eigenvalue A lam}

noncomputable def largestL2SingularValue {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  sSup {sig : ℝ | IsL2SingularValue A sig}

noncomputable def bestRank1Coeff {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  sSup {sig : ℝ | ∃ u v w : Fin n → ℝ, l2NormR u = 1 ∧ l2NormR v = 1 ∧ l2NormR w = 1 ∧
    sig = trilinearForm A u v w}

noncomputable def bestSymRank1Coeff {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  sSup {lam : ℝ | ∃ v : Fin n → ℝ, l2NormR v = 1 ∧ lam = trilinearForm A v v v}

noncomputable def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ S : Fin n → Fin n → Fin n → ℚ,
    (∀ i j k, S i j k = S i k j ∧ S i j k = S j i k ∧ S i j k = S j k i ∧
      S i j k = S k i j ∧ S i j k = S k j i) →
    let A : Fin n → Fin n → Fin n → ℝ := fun i j k => (S i j k : ℝ)
    bestRank1Coeff A = largestL2SingularValue A ∧
    bestRank1Coeff A = spectralNorm222 A ∧
    bestRank1Coeff A = bestSymRank1Coeff A ∧
    bestSymRank1Coeff A = largestL2Eigenvalue A ∧
    bestRank1Coeff A = largestL2Eigenvalue A ∧
    largestL2SingularValue A = spectralNorm222 A ∧
    largestL2Eigenvalue A = spectralNorm222 A

end Audit.A3816s101
