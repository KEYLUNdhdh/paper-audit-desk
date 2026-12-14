import Mathlib

set_option autoImplicit false

namespace Audit.A3306s49

def valsW : ℕ → List ℤ
  | 0 => [1]
  | n + 1 =>
      let p := valsW n
      p ++ [ - ∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * (n + 1)) (3 * k) : ℤ) * p.getD k 0 ]
def W3 (n : ℕ) : ℤ := (valsW n).getD n 0
def W (n : ℕ) : ℤ := if 3 ∣ n then W3 (n / 3) else 0
def claim_1 : Prop :=
  ∀ n : ℕ, (W n = 0 ↔ ¬ 3 ∣ n) ∧ (0 : ℤ) < (-1 : ℤ) ^ n * W (3 * n)

end Audit.A3306s49
