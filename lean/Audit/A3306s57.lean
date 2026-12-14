import Mathlib

set_option autoImplicit false

namespace Audit.A3306s57

def detMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i j => if j.val = i.val + 1 then 1 else if j.val ≤ i.val then 1 / (Nat.factorial (3 * (i.val - j.val + 1)) : ℚ) else 0
def claim_1 : Prop := ∀ (W : ℕ → ℚ) (n : ℕ), 1 ≤ n → W (3 * n) = (-1 : ℚ) ^ n * (Nat.factorial (3 * n) : ℚ) * Matrix.det (detMatrix n)

end Audit.A3306s57
