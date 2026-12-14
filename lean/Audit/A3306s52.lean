import Mathlib

set_option autoImplicit false

namespace Audit.A3306s52

def compSumLe (k n m : ℕ) : ℚ := ∑ i ∈ (Fintype.piFinset (fun _ : Fin k => Finset.range (n + 1))).filter (fun i => (∑ j, i j) = n ∧ ∀ j, 1 ≤ i j ∧ i j ≤ m), ∏ j, (1 / (Nat.factorial (3 * i j) : ℚ))
def claim_1 : Prop := ∀ (Wle : ℕ → ℕ → ℚ) (n m : ℕ), 1 ≤ n → 1 ≤ m → Wle (3 * n) m = (Nat.factorial (3 * n) : ℚ) * ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ k * compSumLe k n m

end Audit.A3306s52
