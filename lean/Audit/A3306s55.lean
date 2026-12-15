import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s55

def trudiSumGe (n m : ℕ) : ℚ := ∑ t ∈ (Fintype.piFinset (fun _ : Fin (n - m + 1) => Finset.range (n + 1))).filter (fun t => ∑ j, (m + j.val) * t j = n), ((Nat.factorial (∑ j, t j) : ℚ) / ∏ j, (Nat.factorial (t j) : ℚ)) * ∏ j, (-1 / (Nat.factorial (3 * (m + j.val)) : ℚ)) ^ (t j)
def claim_1 : Prop := ∀ (Wge : ℕ → ℕ → ℚ) (n m : ℕ), m ≤ n → 1 ≤ m → Wge (3 * n) m = (Nat.factorial (3 * n) : ℚ) * trudiSumGe n m

end Audit.A3306s55
