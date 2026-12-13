import Mathlib

set_option autoImplicit false

namespace Audit.A2883s6

def extBinom (n k : ℤ) : ℤ := if k < 0 then 0 else (∏ t ∈ Finset.range k.toNat, (n - (t : ℤ))) / (k.toNat.factorial : ℤ)
def sgnPow (z : ℤ) : ℤ := if z % 2 = 0 then 1 else -1
def Fentry (k : ℤ) (i j : ℕ) : ℤ := if 0 < k then extBinom (k - 1) ((j : ℤ) - (i : ℤ) - 1) else if i < j then sgnPow ((j : ℤ) - (i : ℤ)) * extBinom (-k - 1 + (j : ℤ) - (i : ℤ)) (-k - 1) else sgnPow ((i : ℤ) - (j : ℤ) - k) * extBinom ((i : ℤ) - (j : ℤ) - 1) (-k)
abbrev BlockIdx (r : ℕ) : Type := Σ a : Fin r, Fin (r - a.1)
def ArEntry (r : ℕ) (x y : BlockIdx r) : ℤ := Fentry ((x.1.1 : ℤ) - (y.1.1 : ℤ)) x.2.1 y.2.1
def ArMatrixQ (r : ℕ) : Matrix (BlockIdx r) (BlockIdx r) ℚ := Matrix.of fun x y => ((ArEntry r x y : ℤ) : ℚ)
def claim_1 : Prop := ∀ r : ℕ, 1 ≤ r → Matrix.rank (ArMatrixQ r) = r

end Audit.A2883s6
