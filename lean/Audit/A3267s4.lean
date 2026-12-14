import Mathlib

set_option autoImplicit false

namespace Audit.A3267s4

def mat3 : Matrix (Fin 6) (Fin 7) ℚ :=
  ![![-5, 0, -5, 0, -1, 0, 0],
    ![0, -2, 0, 2, -2, 0, 0],
    ![2, -2, 1, 0, 0, 0, 0],
    ![0, 0, 2, 1, 0, 0, 0],
    ![-1, -2, 1, 0, 1, 0, 0],
    ![0, 4, 0, 0, 0, -1, -1]]
def claim_1 : Prop :=
  ∀ x : Fin 7 → ℚ, Matrix.mulVec mat3 x = 0 ↔
    ∃ a b : ℚ, x = a • ![0, 0, 0, 0, 0, 1, -1] + b • ![5, 1, -8, 16, 15, 2, 2]

end Audit.A3267s4
