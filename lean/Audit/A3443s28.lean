import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s28

open Polynomial
def claim_1 : Prop :=
  Nat.Prime 3 ∧ (9 : ℕ) = 3 ^ 2 ∧ (81 : ℕ) = 9 ^ 2 ∧
  Nat.gcd ((9 ^ 2 - 1) / (9 - 1)) 8 = 2 ∧
  (9 ^ 2 - 1) / 8 = 10 ∧ (2 : ℕ) = 2 ∧ (8 : ℕ) = 8 ∧
  (1 + 40 * X ^ 8 + 40 * X ^ 10 : ℚ[X]) = 1 + 40 * X ^ 8 + 40 * X ^ 10

end Audit.A3443s28
