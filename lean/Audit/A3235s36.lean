import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s36

noncomputable def bellFun (k : ℕ) (a : ℕ → ℝ) : ℝ :=
  (∏ p ∈ Finset.Icc 1 k, Real.Gamma (a p)) / Real.Gamma (∑ p ∈ Finset.Icc 1 k, a p)
noncomputable def fFun (m n : ℕ) (lam : ℕ → ℕ → ℝ) (t : ℝ) : ℝ :=
  ((∏ i ∈ Finset.Icc 1 m, Real.Gamma (1 + (∑ j ∈ Finset.Icc 1 n, lam i j) * t)) *
    (∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + (∑ i ∈ Finset.Icc 1 m, lam i j) * t))) /
    ((∏ i ∈ Finset.Icc 1 m, ∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + lam i j * t)) ^ 2)
def claim_1 : Prop :=
  ∀ (m n : ℕ) (lam : ℕ → ℕ → ℝ) (t : ℝ),
    (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 n, 0 < lam i j) →
    0 < t →
    fFun m n lam t =
      (1 / t ^ (2 * (m : ℤ) * (n : ℤ) - (m : ℤ) - (n : ℤ))) *
        (∏ i ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc 1 n, lam i j) / ∏ j ∈ Finset.Icc 1 n, lam i j) *
        (1 / ∏ i ∈ Finset.Icc 1 m, bellFun m (fun p => lam i p * t)) *
        (∏ j ∈ Finset.Icc 1 n, (∑ i ∈ Finset.Icc 1 m, lam i j) / ∏ i ∈ Finset.Icc 1 m, lam i j) *
        (1 / ∏ j ∈ Finset.Icc 1 n, bellFun m (fun p => lam p j * t))

end Audit.A3235s36
