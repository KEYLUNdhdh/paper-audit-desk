import Mathlib

set_option autoImplicit false

namespace Audit.A3306s54

def trudiSum (n : ℕ) : ℚ := ∑ t ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range (n + 1))).filter (fun t => ∑ j, (j.val + 1) * t j = n), ((Nat.factorial (∑ j, t j) : ℚ) / ∏ j, (Nat.factorial (t j) : ℚ)) * ∏ j, (-1 / (Nat.factorial (3 * (j.val + 1)) : ℚ)) ^ (t j)
def claim_1 : Prop := ∀ (W : ℕ → ℚ) (n : ℕ), 1 ≤ n → W (3 * n) = (Nat.factorial (3 * n) : ℚ) * trudiSum n

end Audit.A3306s54
