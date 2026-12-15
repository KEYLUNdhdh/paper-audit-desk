import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2527s3

def claim_1 : Prop :=
  ∀ (lam x : ℝ) (bstarK : ℝ → ℕ → ℝ → ℕ → ℝ) (betaStarK : ℝ → ℤ → ℝ → ℕ → ℝ)
    (S1lam : ℝ → ℕ → ℕ → ℝ) (n k : ℕ),
    lam ≠ 0 →
    bstarK lam k x n =
      ∑ l ∈ Finset.range (n + 1), betaStarK lam (-(k : ℤ)) x l * S1lam lam n l

end Audit.A2527s3
