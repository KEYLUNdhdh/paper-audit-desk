import Mathlib

set_option autoImplicit false

namespace Audit.A3306s32

def stepW (L : List ℤ) : List ℤ :=
  let n := L.length
  L ++ [ - ∑ k ∈ Finset.range n, (Nat.choose (3 * n) (3 * k) : ℤ) * L.getD k 0 ]
def wList : ℕ → List ℤ
  | 0 => [1]
  | (n + 1) => stepW (wList n)
def W3 : ℕ → ℤ := fun n => (wList n).getD n 0
def Wle : ℕ → ℤ := fun n => if n % 3 = 0 then W3 (n / 3) else 0
def claim_1 : Prop :=
  ∀ m : ℕ, Wle (6 * m) ≡ 1 [ZMOD (3 : ℤ) ^ 2] ∧ Wle (6 * m + 3) ≡ -1 [ZMOD (3 : ℤ) ^ 2]

end Audit.A3306s32
