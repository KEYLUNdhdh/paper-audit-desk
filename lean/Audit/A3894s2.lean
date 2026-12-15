import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3894s2

def claim_1 : Prop :=
  ∀ (m n : ℕ), n ≤ m / 2 →
  ∀ (P Q : Matrix (Fin m) (Fin m) ℝ),
  P.transpose = P → P * P = P → P.trace = (n : ℝ) →
  Q.transpose = Q → Q * Q = Q → Q.trace = (n : ℝ) →
  (∑ i : Fin m, ∑ j : Fin m, (P i j - Q i j) ^ 2) = 2 * ((n : ℝ) - (P * Q).trace) ∧
  (∑ i : Fin m, ∑ j : Fin m, (P i j - ((n : ℝ) / (m : ℝ)) * (if i = j then 1 else 0)) ^ 2)
    = (n * (m - n) : ℝ) / n

end Audit.A3894s2
