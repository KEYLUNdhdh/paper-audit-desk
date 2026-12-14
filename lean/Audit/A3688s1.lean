import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3688s1

noncomputable def nuclearNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let h : (Matrix.conjTranspose A * A).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_mul]
  ∑ i, Real.sqrt (h.eigenvalues i)

noncomputable def l1Norm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, |S i j|

noncomputable def pcpObjective {n : ℕ} (lam : ℝ) (L S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  nuclearNorm L + lam * l1Norm S

noncomputable def IsTrimmedVersion {n : ℕ}
    (S S' : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, S' i j ≠ 0 → S i j ≠ 0) ∧
    ∀ i j, S' i j ≠ 0 → S' i j = S i j

noncomputable def IsUniqueExactSolution {n : ℕ} (lam : ℝ)
    (M L0 S0 : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L0 + S0 = M ∧
    (∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = M →
      pcpObjective lam L0 S0 ≤ pcpObjective lam L S) ∧
    (∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = M →
      pcpObjective lam L S ≤ pcpObjective lam L0 S0 →
      L = L0 ∧ S = S0)

noncomputable def IsExactSolution {n : ℕ} (lam : ℝ)
    (M L0 S0 : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L0 + S0 = M ∧
    (∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = M →
      pcpObjective lam L0 S0 ≤ pcpObjective lam L S) ∧
    (∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = M →
      pcpObjective lam L S ≤ pcpObjective lam L0 S0 →
      L = L0 ∧ S = S0)

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (lam : ℝ) (L0 S0 S0' : Matrix (Fin n) (Fin n) ℝ),
    0 < lam →
    IsTrimmedVersion S0 S0' →
    IsUniqueExactSolution lam (L0 + S0) L0 S0 →
    IsExactSolution lam (L0 + S0') L0 S0'

end Audit.A3688s1
