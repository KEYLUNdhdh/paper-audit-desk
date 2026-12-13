import Mathlib

set_option autoImplicit false

namespace Audit.A2883s3

def extBinom (n k : ℤ) : ℤ := if k < 0 then 0 else (∏ t ∈ Finset.range k.toNat, (n - (t : ℤ))) / (k.toNat.factorial : ℤ)
def sgnPow (z : ℤ) : ℤ := if z % 2 = 0 then 1 else -1
def Fentry (k : ℤ) (i j : ℕ) : ℤ := if 0 < k then extBinom (k - 1) ((j : ℤ) - (i : ℤ) - 1) else if i < j then sgnPow ((j : ℤ) - (i : ℤ)) * extBinom (-k - 1 + (j : ℤ) - (i : ℤ)) (-k - 1) else sgnPow ((i : ℤ) - (j : ℤ) - k) * extBinom ((i : ℤ) - (j : ℤ) - 1) (-k)
def claim_1 : Prop := ∀ (k : ℤ) (i j : ℕ), Fentry k i j = Fentry (k - 1) i j + Fentry (k - 1) (i + 1) j

end Audit.A2883s3
