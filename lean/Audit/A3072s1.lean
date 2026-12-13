import Mathlib

set_option autoImplicit false

namespace Audit.A3072s1

def irrationalReal (α : ℝ) : Prop :=
  ∀ p q : ℤ, q ≠ 0 → α ≠ (p : ℝ) / (q : ℝ)

def claim_1 : Prop :=
  ∀ (α : ℝ) (a b : ℕ → ℚ) (d : ℕ → ℕ) (ε D : ℝ),
    0 < ε →
    ε < 1 →
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < |((a n : ℝ) * α - (b n : ℝ))| ∧
      |((a n : ℝ) * α - (b n : ℝ))| < ε ^ n) →
    (∀ n : ℕ, ∃ z : ℤ, (d n : ℝ) * (a n : ℝ) = (z : ℝ)) →
    (∀ n : ℕ, ∃ z : ℤ, (d n : ℝ) * (b n : ℝ) = (z : ℝ)) →
    (∀ n : ℕ, (d n : ℝ) < D ^ n) →
    D * ε < 1 →
    irrationalReal α

end Audit.A3072s1
