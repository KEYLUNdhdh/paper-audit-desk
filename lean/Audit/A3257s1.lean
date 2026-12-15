import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s1

def claim_1 : Prop :=
  ∀ (R : Type) [Field R] [Algebra ℚ R] (q : R), q ≠ 0 →
    ∀ (Cop : ℤ → R) (m n : ℤ),
      (q * Cop m * Cop n - Cop (m + 1) * Cop (n - 1) =
        Cop n * Cop m - q * Cop (n - 1) * Cop (m + 1)) ∧
      (Cop m * Cop (m + 1) = (1 / q) * Cop (m + 1) * Cop m)

end Audit.A3257s1
