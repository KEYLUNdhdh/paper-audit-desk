import Mathlib

set_option autoImplicit false

namespace Audit.A2675s3

noncomputable def wedgeMat {m : ℕ} (φ : ℝ → Fin (m * 2) → ℝ) (t : Fin m → ℝ) :
    Matrix (Fin (m * 2)) (Fin (m * 2)) ℝ :=
  fun i c => if (finProdFinEquiv.symm c).2.val = 0 then
    deriv φ (t (finProdFinEquiv.symm c).1) i
  else
    deriv (deriv φ) (t (finProdFinEquiv.symm c).1) i

noncomputable def wronskMat {d : ℕ} (φ : ℝ → Fin d → ℝ) (ts : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun j s => iteratedDeriv (s.val + 1) (fun x => φ x j) (ts s)

def claim_1 : Prop :=
  ∀ (m : ℕ), 0 < m →
  ∀ (φ : ℝ → Fin (m * 2) → ℝ),
    (∀ n : ℕ, ContDiff ℝ n φ) →
    (∀ ts : Fin (m * 2) → ℝ,
      (∀ s, ts s ∈ Set.Icc (0 : ℝ) 1) → (wronskMat φ ts).det ≠ 0) →
    ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∀ (t : Fin m → ℝ),
      (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) →
      StrictMono t →
      (∀ k : Fin m, ∀ h : k.val + 1 < m, δ ≤ t ⟨k.val + 1, h⟩ - t k) →
      c < |(wedgeMat φ t).det|

end Audit.A2675s3
