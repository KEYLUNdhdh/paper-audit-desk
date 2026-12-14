import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s37

open Polynomial
def claim_1 : Prop :=
  Nat.Prime 2 ∧ (4 : ℕ) = 2 ^ 2 ∧ (64 : ℕ) = 4 ^ 3 ∧
  (4 ^ 3 - 1) / 3 = 21 ∧ (3 : ℕ) = 3 ∧ (12 : ℕ) = 12 ∧
  (1 + 21 * X ^ 12 + 42 * X ^ 18 : ℚ[X]) = 1 + 21 * X ^ 12 + 42 * X ^ 18

end Audit.A3443s37
