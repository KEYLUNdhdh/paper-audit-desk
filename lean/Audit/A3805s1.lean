import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s1

noncomputable def claim_1 : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ x : ℝ, 0 < x →
    deriv (deriv (fun t : ℝ => Real.log ((t * lam + 1) ^ ((t - 1) / t)))) x =
      (x * lam * (2 + 3 * x * lam - x ^ 2 * lam) -
        2 * (x * lam + 1) ^ 2 * Real.log (x * lam + 1)) /
        (x ^ 3 * (x * lam + 1) ^ 2) ∧
    0 < (x * lam * (2 + 3 * x * lam - x ^ 2 * lam) -
        2 * (x * lam + 1) ^ 2 * Real.log (x * lam + 1)) /
        (x ^ 3 * (x * lam + 1) ^ 2)

end Audit.A3805s1
