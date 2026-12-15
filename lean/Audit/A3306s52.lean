import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s52

def compSumGe (k n m : ℕ) : ℚ := ∑ i ∈ (Fintype.piFinset (fun _ : Fin k => Finset.range (n + 1))).filter (fun i => (∑ j, i j) = n ∧ ∀ j, m ≤ i j), ∏ j, (1 / (Nat.factorial (3 * i j) : ℚ))
def claim_1 : Prop := ∀ (Wge : ℕ → ℕ → ℚ) (n m : ℕ), 1 ≤ n → 1 ≤ m → Wge (3 * n) m = (Nat.factorial (3 * n) : ℚ) * ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ k * compSumGe k n m

end Audit.A3306s52
