import Mathlib

set_option autoImplicit false

namespace Audit.A3306s83

def EF : ℕ → ℕ → ℚ
  | 0, _ => 0
  | f + 1, 0 => 1
  | f + 1, N + 1 => if (N + 1) % 2 = 1 then 0 else -∑ k ∈ Finset.range ((N + 1) / 2), (Nat.choose (N + 1) (2 * k) : ℚ) * EF f (2 * k)
def Eseq (n : ℕ) : ℚ := EF (n + 1) n
def tF : ℕ → ℕ → ℕ → ℚ
  | 0, n, k => if k = n then 1 else 0
  | f + 1, n, k => if n < 2 then (if k = n then 1 else 0) else if k < 2 then -(((n - 2 : ℕ) : ℚ) ^ 2 / 4) * tF f (n - 2) k else tF f (n - 2) (k - 2) - (((n - 2 : ℕ) : ℚ) ^ 2 / 4) * tF f (n - 2) k
def tseq (n k : ℕ) : ℚ := tF (n + 1) n k
def claim_1 : Prop := ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (4 : ℚ) ^ (n - j) * tseq (2 * n + 1) (2 * j + 1) * Eseq (2 * j) = (-1 : ℚ) ^ n * (Nat.factorial (2 * n) : ℚ)

end Audit.A3306s83
