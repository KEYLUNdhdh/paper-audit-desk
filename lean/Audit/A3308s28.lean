import Mathlib

set_option autoImplicit false

namespace Audit.A3308s28

noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (lam : ℕ → ℕ → ℝ) (alp : ℕ → ℝ) (bet : ℕ → ℝ) (rho : ℝ) (i0 : ℕ),
    (∀ i : ℕ, i < m → ∀ j : ℕ, j < n → 0 < lam (i + 1) (j + 1)) →
    (∀ i : ℕ, i < m → alp (i + 1) = ∑ j ∈ Finset.range n, lam (i + 1) (j + 1)) →
    (∀ j : ℕ, j < n → bet (j + 1) = ∑ i ∈ Finset.range m, lam (i + 1) (j + 1)) →
    Filter.Tendsto (fun t : ℝ => ((m : ℝ) + (n : ℝ) - (m : ℝ) * (n : ℝ) * rho) / 2 * Real.log (2 * Real.pi) + Real.log (((∏ i ∈ Finset.range m, Real.rpow (alp (i + 1) * t) (alp (i + 1) * t + 1 / 2)) * (∏ j ∈ Finset.range n, Real.rpow (bet (j + 1) * t) (bet (j + 1) * t + 1 / 2))) / (Real.rpow (∏ j ∈ Finset.range n, ∏ j ∈ Finset.range n, Real.rpow (lam (i0 + 1) (j + 1) * t) (lam (i0 + 1) (j + 1) * t + 1 / 2)) rho)) - (2 - rho) * t * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, lam (i + 1) (j + 1))) Filter.atTop Filter.atTop

end Audit.A3308s28
