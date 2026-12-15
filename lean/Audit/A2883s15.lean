import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s15

def claim_1 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) Bool),
    ∃ (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, M i j = false → A i j = 0) ∧
      (∀ i j, M i j = true → A i j ≠ 0) ∧
      Matrix.rank A = k ∧
      ∀ (A' : Matrix (Fin n) (Fin n) ℝ),
        (∀ i j, M i j = false → A' i j = 0) →
        (∀ i j, M i j = true → A' i j ≠ 0) →
        k ≤ Matrix.rank A'

end Audit.A2883s15
