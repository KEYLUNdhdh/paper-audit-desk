import Mathlib

set_option autoImplicit false

namespace Audit.A3306s55

def trudiSumLe (n m : ℕ) : ℚ := ∑ t ∈ (Fintype.piFinset (fun _ : Fin m => Finset.range (n + 1))).filter (fun t => ∑ j, (j.val + 1) * t j = n), ((Nat.factorial (∑ j, t j) : ℚ) / ∏ j, (Nat.factorial (t j) : ℚ)) * ∏ j, (-1 / (Nat.factorial (3 * (j.val + 1)) : ℚ)) ^ (t j)
def claim_1 : Prop := ∀ (Wle : ℕ → ℕ → ℚ) (n m : ℕ), m ≤ n → 1 ≤ m → Wle (3 * n) m = (Nat.factorial (3 * n) : ℚ) * trudiSumLe n m

end Audit.A3306s55
