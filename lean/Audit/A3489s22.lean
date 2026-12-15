import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s22

def claim_1 : Prop :=
  ∀ N : ℕ, Odd N →
    ∀ fixI fixR fixRA fixRCA : ℕ,
      fixI = 2 ^ N →
      fixR = 2 * 2 ^ ((N - 1) / 2) →
      fixRA = 2 * 2 ^ ((N - 1) / 2) →
      fixRCA = 2 * 2 ^ ((N - 1) / 2) →
      (Odd ((N - 1) / 2) →
        (1 / 8 : ℚ) * ((fixI + fixR + fixRA : ℕ) : ℚ) =
          (2 : ℚ) ^ (N - 3) + (2 : ℚ) ^ (((N - 1) / 2) - 1)) ∧
      (Even ((N - 1) / 2) →
        (1 / 8 : ℚ) * ((fixI + fixR + fixRCA : ℕ) : ℚ) =
          (2 : ℚ) ^ (N - 3) + (2 : ℚ) ^ (((N - 1) / 2) - 1))

end Audit.A3489s22
