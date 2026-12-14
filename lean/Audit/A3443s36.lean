import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s36

open Polynomial
def claim_1 : Prop :=
  Nat.Prime 2 ∧ (4 : ℕ) = 2 ^ 2 ∧ (4096 : ℕ) = 4 ^ 6 ∧
  (4 ^ 6 - 1) / 9 = 455 ∧ (6 : ℕ) = 6 ∧ (336 : ℕ) = 336 ∧
  (1 + 2730 * X ^ 336 + 1365 * X ^ 352 : ℚ[X]) =
    1 + 2730 * X ^ 336 + 1365 * X ^ 352

end Audit.A3443s36
