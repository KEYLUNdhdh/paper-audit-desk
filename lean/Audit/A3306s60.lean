import Mathlib

set_option autoImplicit false

namespace Audit.A3306s60

def matInv (W : ℕ → ℚ) (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    if (j : ℕ) = (i : ℕ) + 1 then 1
    else if (j : ℕ) ≤ (i : ℕ) then
      W (3 * ((i : ℕ) - (j : ℕ) + 1)) / (((3 * ((i : ℕ) - (j : ℕ) + 1)).factorial : ℕ) : ℚ)
    else 0
def claim_1 : Prop :=
  ∀ (W : ℕ → ℚ) (n : ℕ), n ≥ 1 →
    (-1) ^ n / (((3 * n).factorial : ℕ) : ℚ) = (matInv W n).det

end Audit.A3306s60
