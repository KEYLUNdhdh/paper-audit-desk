import Mathlib

set_option autoImplicit false

namespace Audit.A3235s35

noncomputable def fFun (m n : ℕ) (lam : ℕ → ℕ → ℝ) (alpha beta : ℕ → ℝ) (rho : ℝ) (t : ℝ) : ℝ :=
  ((∏ i ∈ Finset.Icc 1 m, Real.Gamma (1 + alpha i * t)) *
    (∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + beta j * t))) /
    ((∏ i ∈ Finset.Icc 1 m, ∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + lam i j * t)) ^ rho)
noncomputable def multiCoeffNum (num : ℝ) (s : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  Real.Gamma (1 + num) / ∏ k ∈ s, Real.Gamma (1 + a k)
def claim_1 : Prop :=
  ∀ (m n : ℕ) (lam : ℕ → ℕ → ℝ) (alpha beta : ℕ → ℝ) (t : ℝ),
    0 < m → 0 < n → 0 < t →
    (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 n, 0 < lam i j) →
    (∀ i ∈ Finset.Icc 1 m, alpha i = ∑ j ∈ Finset.Icc 1 n, lam i j) →
    (∀ j ∈ Finset.Icc 1 n, beta j = ∑ i ∈ Finset.Icc 1 m, lam i j) →
    fFun m n lam alpha beta 2 t =
      ((∏ i ∈ Finset.Icc 1 m,
        Real.Gamma (1 + (∑ j ∈ Finset.Icc 1 n, lam i j) * t) /
          ∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + lam i j * t)) *
       (∏ j ∈ Finset.Icc 1 n,
        Real.Gamma (1 + (∑ i ∈ Finset.Icc 1 m, lam i j) * t) /
          ∏ i ∈ Finset.Icc 1 m, Real.Gamma (1 + lam i j * t))) ∧
      ((∏ i ∈ Finset.Icc 1 m,
        Real.Gamma (1 + (∑ j ∈ Finset.Icc 1 n, lam i j) * t) /
          ∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + lam i j * t)) *
       (∏ j ∈ Finset.Icc 1 n,
        Real.Gamma (1 + (∑ i ∈ Finset.Icc 1 m, lam i j) * t) /
          ∏ i ∈ Finset.Icc 1 m, Real.Gamma (1 + lam i j * t))) =
      ((∏ i ∈ Finset.Icc 1 m,
        multiCoeffNum ((∑ j ∈ Finset.Icc 1 n, lam i j) * t) (Finset.Icc 1 m)
          (fun k => lam i k * t)) *
       (∏ j ∈ Finset.Icc 1 n,
        multiCoeffNum ((∑ i ∈ Finset.Icc 1 m, lam i j) * t) (Finset.Icc 1 m)
          (fun k => lam k j * t)))

end Audit.A3235s35
