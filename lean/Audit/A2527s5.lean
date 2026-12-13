import Mathlib

set_option autoImplicit false

namespace Audit.A2527s5

noncomputable def logLam (lam t : ℝ) : ℝ := (t ^ lam - 1) / lam

def falling (x : ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, (x - (i : ℝ))

noncomputable def claim_1 : Prop :=
  ∀ (lam x t : ℝ), lam ≠ 0 →
    ∀ (bstar : ℕ → ℝ → ℝ) (bstarNum : ℕ → ℝ) (bstarK : ℕ → ℕ → ℝ → ℝ),
      (∀ l, bstarNum l = bstar l 0) →
      (∀ n : ℕ, bstar n x =
        ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * bstarNum l * falling x (n - l)) ∧
      (∀ k : ℕ, ∑' n : ℕ, bstarK k n x * t ^ n / (n.factorial : ℝ) =
        (((1 + t) - (1 + t)⁻¹) / logLam lam (1 + t)) ^ k * (1 + t) ^ x)

end Audit.A2527s5
