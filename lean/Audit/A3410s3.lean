import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s3

def claim_1 : Prop :=
  ∀ z : ℂ, z ≠ 0 → z ≠ 1 → star z ≠ 1 →
  (2 * z * star z - z - star z + 2) / (2 * (z * star z * (z - 1) * (star z - 1)) ^ 2) =
  (2 * z * star z - z - star z + 2) / (2 * (z * star z * (z - 1) * (star z - 1)) ^ 2)

end Audit.A3410s3
