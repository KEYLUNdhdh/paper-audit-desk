import Mathlib

set_option autoImplicit false

namespace Audit.A3308s29

noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (lam : ℕ → ℕ → ℝ) (alp : ℕ → ℝ) (bet : ℕ → ℝ) (rho : ℝ) (i0 : ℕ),
    (∀ i : ℕ, i < m → ∀ j : ℕ, j < n → 0 < lam (i + 1) (j + 1)) →
    (∀ i : ℕ, i < m → alp (i + 1) = ∑ j ∈ Finset.range n, lam (i + 1) (j + 1)) →
    (∀ j : ℕ, j < n → bet (j + 1) = ∑ i ∈ Finset.range m, lam (i + 1) (j + 1)) →
    Filter.Tendsto (fun t : ℝ => (((m : ℝ) + (n : ℝ) - (m : ℝ) * (n : ℝ) * rho) / 2 * Real.log (2 * Real.pi)) + (1 / 2 * Real.log (((∏ i ∈ Finset.range m, alp (i + 1)) * (∏ j ∈ Finset.range n, bet (j + 1))) / (∏ j ∈ Finset.range n, ∏ j ∈ Finset.range n, Real.rpow (lam (i0 + 1) (j + 1)) rho))) + (((m : ℝ) + (n : ℝ) - (m : ℝ) * (n : ℝ) * rho) / 2 * Real.log t + t * Real.log (((∏ i ∈ Finset.range m, Real.rpow (alp (i + 1)) (alp (i + 1))) * (∏ j ∈ Finset.range n, Real.rpow (bet (j + 1)) (bet (j + 1)))) / (Real.rpow (∏ j ∈ Finset.range n, ∏ j ∈ Finset.range n, Real.rpow (lam (i0 + 1) (j + 1)) (lam (i0 + 1) (j + 1))) rho)) + t * (Real.log t - 1) * (2 - rho) * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, lam (i + 1) (j + 1)))) Filter.atTop Filter.atTop

end Audit.A3308s29
