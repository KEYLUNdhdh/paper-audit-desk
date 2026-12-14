import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s26

open Polynomial
def claim_1 : Prop :=
  Nat.Prime 3 ∧ (3 : ℕ) = 3 ^ 1 ∧ (81 : ℕ) = 3 ^ 4 ∧
  Nat.gcd ((3 ^ 4 - 1) / (3 - 1)) 2 = 2 ∧
  (3 ^ 4 - 1) / 2 = 40 ∧ (4 : ℕ) = 4 ∧ (24 : ℕ) = 24 ∧
  (1 + 40 * X ^ 24 + 40 * X ^ 30 : ℚ[X]) = 1 + 40 * X ^ 24 + 40 * X ^ 30

end Audit.A3443s26
