import Mathlib

set_option autoImplicit false

namespace Audit.A3306s42

def stepW (L : List ℤ) : List ℤ :=
  let n := L.length
  L ++ [ - ∑ k ∈ Finset.range n, (Nat.choose (3 * n) (3 * k) : ℤ) * L.getD k 0 ]
def wList : ℕ → List ℤ
  | 0 => [1]
  | (n + 1) => stepW (wList n)
def W3 : ℕ → ℤ := fun n => (wList n).getD n 0
def Wle : ℕ → ℤ := fun n => if n % 3 = 0 then W3 (n / 3) else 0
def CW : ℕ → ℤ := fun n => (-1) ^ n * Wle n
def claim_1 : Prop :=
  CW (3 * 0) = 1 ∧ CW (3 * 1) = 1 ∧ CW (3 * 2) = 19 ∧ CW (3 * 3) = 1513 ∧
  CW (3 * 4) = 315523 ∧ CW (3 * 5) = 136085041 ∧ CW (3 * 6) = 105261234643 ∧
  CW (3 * 7) = 132705221399353 ∧ CW (3 * 8) = 254604707462013571 ∧
  CW (3 * 9) = 705927677520644167681 ∧ CW (3 * 10) = 2716778010767155313771539

end Audit.A3306s42
