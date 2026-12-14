import Mathlib

set_option autoImplicit false

namespace Audit.A3235s32

noncomputable def bellM (m : ℕ) (a : ℕ → ℝ) : ℝ :=
  (∏ p ∈ Finset.range m, Real.Gamma (a (p + 1))) / Real.Gamma (∑ p ∈ Finset.range m, a (p + 1))
noncomputable def claim_1 : Prop :=
  ∀ (m n ell : ℕ) (lam : ℕ → ℕ → ℝ) (theta : ℕ → ℝ) (y : ℕ → ℝ),
    0 < m → 0 < n →
    (∀ k : ℕ, k < ell → 0 < theta (k + 1) ∧ theta (k + 1) < 1) →
    (∑ k ∈ Finset.range ell, theta (k + 1)) = 1 →
    (∀ i : ℕ, i < m → ∀ j : ℕ, j < n → 0 < lam (i + 1) (j + 1)) →
    (∀ k : ℕ, k < ell → 0 < y (k + 1)) →
    (((∏ i ∈ Finset.range m, bellM m (fun p : ℕ => lam (i + 1) (p + 1) * (∑ k ∈ Finset.range ell, theta (k + 1) * y (k + 1)))) / (∏ k ∈ Finset.range ell, Real.rpow (∏ i ∈ Finset.range m, bellM m (fun p : ℕ => lam (i + 1) (p + 1) * y (k + 1))) (theta (k + 1)))) * ((∏ j ∈ Finset.range n, bellM m (fun p : ℕ => lam (p + 1) (j + 1) * (∑ k ∈ Finset.range ell, theta (k + 1) * y (k + 1)))) / (∏ k ∈ Finset.range ell, Real.rpow (∏ j ∈ Finset.range n, bellM m (fun p : ℕ => lam (p + 1) (j + 1) * y (k + 1))) (theta (k + 1))))) ≥ (((∏ k ∈ Finset.range ell, Real.rpow (y (k + 1)) ((2 * (m : ℝ) * (n : ℝ) - (m : ℝ) - (n : ℝ)) * theta (k + 1))) / (∑ k ∈ Finset.range ell, Real.rpow (theta (k + 1) * y (k + 1)) (2 * (m : ℝ) * (n : ℝ) - (m : ℝ) - (n : ℝ)))) * (∏ i ∈ Finset.range m, (∑ j ∈ Finset.range n, lam (i + 1) (j + 1)) / (∏ j ∈ Finset.range n, lam (i + 1) (j + 1))) * (∏ j ∈ Finset.range n, (∑ i ∈ Finset.range m, lam (i + 1) (j + 1)) / (∏ i ∈ Finset.range m, lam (i + 1) (j + 1))) * (∏ k ∈ Finset.range ell, Real.rpow ((∏ i ∈ Finset.range m, (∏ j ∈ Finset.range n, lam (i + 1) (j + 1)) / (∑ j ∈ Finset.range n, lam (i + 1) (j + 1))) * (∏ j ∈ Finset.range n, (∏ i ∈ Finset.range m, lam (i + 1) (j + 1)) / (∑ i ∈ Finset.range m, lam (i + 1) (j + 1)))) (theta (k + 1))))

end Audit.A3235s32
