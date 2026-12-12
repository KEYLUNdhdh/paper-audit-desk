import Mathlib

set_option autoImplicit false

namespace Audit.A2675s1

def claim_1 : Prop :=
  ∀ (d : ℕ) (φ : Fin d → ℝ → ℝ),
    Even d →
    (∀ i : Fin d, ∀ k : ℕ, ContDiff ℝ k (φ i)) →
    (∀ t : Fin d → ℝ,
      (∀ j : Fin d, t j ∈ Set.Icc (0 : ℝ) 1) →
      Matrix.det (fun i s => iteratedDeriv s.val (φ i) (t s)) ≠ 0) →
    ∃ c C : ℝ,
      0 < c ∧ c ≤ C ∧
      ∀ t : Fin d → ℝ,
        (∀ j : Fin d, t j ∈ Set.Icc (0 : ℝ) 1) →
        c * (∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => j ≠ i), |t i - t j|) ≤
          |Matrix.det (fun i j => deriv (φ i) (t j))| ∧
        |Matrix.det (fun i j => deriv (φ i) (t j))| ≤
          C * (∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => j ≠ i), |t i - t j|)

end Audit.A2675s1
