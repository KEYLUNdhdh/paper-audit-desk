import Mathlib

set_option autoImplicit false

namespace Audit.A3308s7

noncomputable def gRatio (m n : ℕ) (lam : ℕ → ℕ → ℝ) (alp : ℕ → ℝ) (bet : ℕ → ℝ) (t : ℝ) : ℝ :=
  ((∏ i ∈ Finset.range m, Real.Gamma (alp (i + 1) * t + 1)) * (∏ j ∈ Finset.range n, Real.Gamma (bet (j + 1) * t + 1))) / (∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n, Real.Gamma (lam (i + 1) (j + 1) * t + 1))
noncomputable def LogCompletelyMonotonicPos (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → 0 < f x) ∧ ∀ k : ℕ, 0 < k → ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k (fun s : ℝ => Real.log (f s)) x
noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (lam : ℕ → ℕ → ℝ) (alp : ℕ → ℝ) (bet : ℕ → ℝ),
    0 < m → 0 < n →
    (∀ i : ℕ, i < m → 0 < alp (i + 1) ∧ alp (i + 1) ≤ 1) →
    (∀ j : ℕ, j < n → 0 < bet (j + 1) ∧ bet (j + 1) ≤ 1) →
    (∀ i : ℕ, i < m → ∀ j : ℕ, j < n → 0 < lam (i + 1) (j + 1) ∧ lam (i + 1) (j + 1) ≤ 1) →
    (∀ i : ℕ, i < m → (∑ j ∈ Finset.range n, lam (i + 1) (j + 1)) = alp (i + 1)) →
    (∀ j : ℕ, j < n → (∑ i ∈ Finset.range m, lam (i + 1) (j + 1)) = bet (j + 1)) →
    ((∑ i ∈ Finset.range m, alp (i + 1)) = (∑ j ∈ Finset.range n, bet (j + 1)) ∧ (∑ j ∈ Finset.range n, bet (j + 1)) = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, lam (i + 1) (j + 1)) ∧ (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, lam (i + 1) (j + 1)) = (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, lam (i + 1) (j + 1)) ∧ (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, lam (i + 1) (j + 1)) ≤ 1) →
    LogCompletelyMonotonicPos (gRatio m n lam alp bet)

end Audit.A3308s7
