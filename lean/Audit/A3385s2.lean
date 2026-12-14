import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3385s2

def claim_1 : Prop :=
  ∀ (m s : ℕ) (k : Fin s → ℕ),
    (∑ i, k i) = m →
    (1 / (m : ℝ) ^ m) *
        ((Nat.factorial m : ℝ) / ∏ i, (Nat.factorial (k i) : ℝ)) *
        ∏ i, ((k i : ℝ) ^ (k i))
      =
    ((Nat.factorial m : ℝ) / (m : ℝ) ^ m) *
      ∏ i, (((k i : ℝ) ^ (k i)) / (Nat.factorial (k i) : ℝ))

end Audit.A3385s2
