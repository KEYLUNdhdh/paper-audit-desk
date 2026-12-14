import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s32

open Polynomial
def claim_1 : Prop :=
  Nat.Prime 3 ∧ (9 : ℕ) = 3 ^ 2 ∧ (81 : ℕ) = 9 ^ 2 ∧
  Nat.gcd ((9 ^ 2 - 1) / (9 - 1)) 16 = 2 ∧
  (9 ^ 2 - 1) / 16 = 5 ∧ (2 : ℕ) = 2 ∧ (4 : ℕ) = 4 ∧
  (1 + 40 * X ^ 4 + 40 * X ^ 5 : ℚ[X]) = 1 + 40 * X ^ 4 + 40 * X ^ 5

end Audit.A3443s32
