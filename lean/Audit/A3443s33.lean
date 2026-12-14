import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s33

open Polynomial
def claim_1 : Prop :=
  Nat.Prime 3 ∧ (3 : ℕ) = 3 ^ 1 ∧ (81 : ℕ) = 3 ^ 4 ∧
  Nat.gcd ((3 ^ 4 - 1) / (3 - 1)) 4 = 4 ∧
  (3 ^ 4 - 1) / 4 = 20 ∧ (4 : ℕ) = 4 ∧ (12 : ℕ) = 12 ∧
  (1 + 60 * X ^ 12 + 20 * X ^ 18 : ℚ[X]) = 1 + 60 * X ^ 12 + 20 * X ^ 18 ∧
  (1 + 60 * X ^ 12 + 20 * X ^ 18 : ℚ[X]) ≠ 1 + 40 * X ^ 24 + 40 * X ^ 30

end Audit.A3443s33
