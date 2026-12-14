import Mathlib

set_option autoImplicit false

namespace Audit.A3306s31

def stepW (L : List ℤ) : List ℤ :=
  let n := L.length
  L ++ [ - ∑ k ∈ Finset.range n, (Nat.choose (3 * n) (3 * k) : ℤ) * L.getD k 0 ]
def wList : ℕ → List ℤ
  | 0 => [1]
  | (n + 1) => stepW (wList n)
def W3 : ℕ → ℤ := fun n => (wList n).getD n 0
def Wle : ℕ → ℤ := fun n => if n % 3 = 0 then W3 (n / 3) else 0
def claim_1 : Prop :=
  ∀ n : ℕ, (∃ z : ℤ, (Wle (3 * n) : ℚ) = (z : ℚ)) ∧ Wle (3 * n) ≡ (-1) ^ n [ZMOD 9]

end Audit.A3306s31
