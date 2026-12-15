import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3267s3

def mat1 : Matrix (Fin 2) (Fin 3) ℚ := ![![40, 0, -15], ![40, -15, 0]]
def claim_1 : Prop :=
  (Matrix.mulVec mat1 ![3, 8, 8] = 0) ∧
  (∀ x : Fin 3 → ℚ, Matrix.mulVec mat1 x = 0 ↔ ∃ c : ℚ, x = c • ![3, 8, 8]) ∧
  ((![3, 8, 8] : Fin 3 → ℚ) = (11520 : ℚ) • ![(1 : ℚ) / 3840, 1 / 1440, 1 / 1440]) ∧
  ((3840 : ℚ) = 3840 ∧ (1440 : ℚ) = 1440 ∧ (1440 : ℚ) = 1440)

end Audit.A3267s3
