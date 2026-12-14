import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s35

open Polynomial
def claim_1 : Prop :=
  Nat.Prime 2 ∧ (4 : ℕ) = 2 ^ 2 ∧ (4096 : ℕ) = 4 ^ 6 ∧
  (4 ^ 6 - 1) / 3 = 1365 ∧ (6 : ℕ) = 6 ∧ (1008 : ℕ) = 1008 ∧
  (1 + 2730 * X ^ 1008 + 1365 * X ^ 1056 : ℚ[X]) =
    1 + 2730 * X ^ 1008 + 1365 * X ^ 1056

end Audit.A3443s35
