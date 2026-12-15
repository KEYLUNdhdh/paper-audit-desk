import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3072s1

def claim_1 : Prop :=
  ∀ (α : ℝ) (a b : ℕ → ℚ) (ε : ℝ) (d : ℕ → ℕ) (D : ℝ),
    (0 < ε ∧ ε < 1) →
    (∃ N, ∀ n ≥ N, 0 < |(a n : ℝ) * α - (b n : ℝ)| ∧ |(a n : ℝ) * α - (b n : ℝ)| < ε ^ n) →
    (∀ n, (∃ k : ℤ, (d n : ℚ) * a n = k) ∧ (∃ k : ℤ, (d n : ℚ) * b n = k) ∧ (d n : ℝ) < D ^ n) →
    D * ε < 1 →
    Irrational α

end Audit.A3072s1
