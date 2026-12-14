import Mathlib

set_option autoImplicit false

namespace Audit.A3308s25

noncomputable def fRatio (m n : ℕ) (lam : ℕ → ℕ → ℝ) (alp : ℕ → ℝ) (bet : ℕ → ℝ) (rho : ℝ) (t : ℝ) : ℝ :=
  ((∏ i ∈ Finset.range m, Real.Gamma (1 + alp (i + 1) * t)) * (∏ j ∈ Finset.range n, Real.Gamma (1 + bet (j + 1) * t))) / (((∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n, Real.Gamma (1 + lam (i + 1) (j + 1) * t))) ^ rho)
noncomputable def CompletelyMonotonicPos (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k f x
noncomputable def BernsteinPos (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → 0 ≤ f x) ∧ CompletelyMonotonicPos (deriv f)
noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (lam : ℕ → ℕ → ℝ) (alp : ℕ → ℝ) (bet : ℕ → ℝ) (rho : ℝ),
    (∀ i : ℕ, i < m → ∀ j : ℕ, j < n → 0 < lam (i + 1) (j + 1)) →
    (∀ i : ℕ, i < m → alp (i + 1) = ∑ j ∈ Finset.range n, lam (i + 1) (j + 1)) →
    (∀ j : ℕ, j < n → bet (j + 1) = ∑ i ∈ Finset.range m, lam (i + 1) (j + 1)) →
    BernsteinPos (fun t : ℝ => deriv (fun s : ℝ => Real.log (fRatio m n lam alp bet rho s)) t)

end Audit.A3308s25
