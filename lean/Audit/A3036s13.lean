import Mathlib

set_option autoImplicit false

namespace Audit.A3036s13

def claim_1 : Prop :=
  ∀ (n : ℕ) (N : ℕ → ℕ) (lam : ℕ → ℕ → ℝ),
    0 < n →
    (∏ i ∈ Finset.Icc 2 (N n), lam n i) =
      ((3 : ℝ) / 2) ^ (N (n - 1)) *
        (∏ i ∈ Finset.Icc 2 (N (n - 1)), lam (n - 1) i / 2) ∧
    (∏ i ∈ Finset.Icc 2 (N n), lam n i) =
      ((3 : ℝ) ^ (N (n - 1)) / (2 : ℝ) ^ (2 * (N (n - 1) : ℤ) - 1)) *
        (∏ i ∈ Finset.Icc 2 (N (n - 1)), lam (n - 1) i)

end Audit.A3036s13
