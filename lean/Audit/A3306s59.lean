import Mathlib

set_option autoImplicit false

namespace Audit.A3306s59

def matGe (m n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    if (j : ℕ) = (i : ℕ) + 1 then 1
    else if (j : ℕ) ≤ (i : ℕ) ∧ m ≤ (i : ℕ) - (j : ℕ) + 1 then
      1 / (((3 * ((i : ℕ) - (j : ℕ) + 1)).factorial : ℕ) : ℚ)
    else 0
def claim_1 : Prop :=
  ∀ (Wge : ℕ → ℕ → ℚ) (n m : ℕ), n ≥ m → m ≥ 1 →
    Wge (3 * n) m = (-1) ^ n * (((3 * n).factorial : ℕ) : ℚ) * (matGe m n).det

end Audit.A3306s59
