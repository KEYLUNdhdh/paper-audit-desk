import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2887s3

def BigO (f g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ n : ℕ, N ≤ n → |f n| ≤ C * g n

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ x : ℕ → ℝ,
      BigO x (fun n => (n : ℝ) ^ (1 / 2 - ε)) →
      ∃ r : ℕ → ℝ,
        BigO r (fun n => (n : ℝ) ^ (-ε)) ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          x n = Real.exp (x n) * (1 + r n)

end Audit.A2887s3
