import Mathlib

set_option autoImplicit false

namespace Audit.A3306s45

def valsW : ℕ → List ℤ
  | 0 => [1]
  | n + 1 =>
      let p := valsW n
      p ++ [ - ∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * (n + 1)) (3 * k) : ℤ) * p.getD k 0 ]
def W3 (n : ℕ) : ℤ := (valsW n).getD n 0
def W (n : ℕ) : ℤ := if 3 ∣ n then W3 (n / 3) else 0
def claim_1 : Prop :=
  ∀ n : ℕ, n ≥ 2 →
    W (9 * n + 6) =
      - (∑ k ∈ Finset.range (n + 1), (Nat.choose (9 * n + 6) (9 * k) : ℤ) * W (9 * k)) -
      (∑ k ∈ Finset.range (n + 1), (Nat.choose (9 * n + 6) (9 * k + 3) : ℤ) * W (9 * k + 3)) -
      (∑ k ∈ Finset.range n, (Nat.choose (9 * n + 6) (9 * k + 6) : ℤ) * W (9 * k + 6)) ∧
    W (9 * n + 6) ≡ -0 - 0 + (-1 : ℤ) ^ (n - 1) * 8 [ZMOD 3 ^ 3] ∧
    -0 - 0 + (-1 : ℤ) ^ (n - 1) * 8 = (-1 : ℤ) ^ (n - 1) * 8 ∧
    W (9 * n + 6) ≡ (-1 : ℤ) ^ (n - 1) * 8 [ZMOD 3 ^ 3]

end Audit.A3306s45
