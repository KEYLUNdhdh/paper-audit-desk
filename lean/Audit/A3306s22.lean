import Mathlib

set_option autoImplicit false

namespace Audit.A3306s22

def B27 : ℕ → ℕ → ℕ → ℤ → ℕ → ℤ := fun n off lim mult p => ∑ k ∈ Finset.range (lim + 1), ((Nat.choose (27 * n) (27 * k + off) : ℕ) : ℤ) * (-1 : ℤ) ^ (k + p) * mult
def claim_1 : Prop := ∀ n : ℕ, 1 ≤ n →
  ((B27 n 0 n 1 0 ≡ (if n = 1 then 0 else if n = 2 then -18 else 0) [ZMOD 81]) ∧
  (B27 n 3 (n - 1) 1 1 ≡ (if n = 1 then -9 else 0) [ZMOD 81]) ∧
  (B27 n 6 n 19 0 ≡ (if n = 1 then 36 else 0) [ZMOD 81]) ∧
  (B27 n 9 (n - 1) 26 0 ≡ (if n = 1 then -3 else if n = 2 then 9 else 0) [ZMOD 81]) ∧
  (B27 n 12 n 28 0 ≡ (if n = 1 then 45 else 0) [ZMOD 81]) ∧
  (B27 n 15 (n - 1) 19 1 ≡ (if n = 1 then 36 else 0) [ZMOD 81]) ∧
  (B27 n 18 n 28 0 ≡ (if n = 1 then 3 else if n = 2 then 9 else 0) [ZMOD 81]) ∧
  (B27 n 21 (n - 1) 26 0 ≡ (if n = 1 then -36 else 0) [ZMOD 81]) ∧
  (B27 n 24 n 1 0 ≡ (if n = 1 then 9 else 0) [ZMOD 81]))

end Audit.A3306s22
