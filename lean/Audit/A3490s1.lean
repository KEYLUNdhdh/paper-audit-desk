import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s1

def IsCapSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ¬ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b + c = 0

def claim_1 : Prop :=
  ∀ N : ℕ, 0 < N →
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ,
      ∀ A : Finset (Fin N → ZMod 3), IsCapSet A →
        (A.card : ℝ) / (3 : ℝ) ^ N ≤ C / (N : ℝ) ^ (1 + ε)

end Audit.A3490s1
