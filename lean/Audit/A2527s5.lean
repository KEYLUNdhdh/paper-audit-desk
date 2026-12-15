import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2527s5

def fallOrd (x : ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, (x - (i : ℝ))

def claim_1 : Prop :=
  ∀ (lam x : ℝ) (bstar1 : ℝ → ℝ → ℕ → ℝ) (bstarNum : ℝ → ℕ → ℝ)
    (bstarK : ℝ → ℕ → ℝ → ℕ → ℝ) (n k : ℕ),
    lam ≠ 0 →
    (∀ l : ℕ, bstarNum lam l = bstar1 lam 0 l) →
    bstar1 lam x n =
        ∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l : ℝ) * bstarNum lam l * fallOrd x (n - l) ∧
    ∀ t : ℝ,
      HasSum (fun m : ℕ => bstarK lam k x m * t ^ m / (Nat.factorial m : ℝ))
        ((((1 + t) - (1 + t)⁻¹) / (((1 + t) ^ lam - 1) / lam)) ^ k * (1 + t) ^ x)

end Audit.A2527s5
