import Mathlib

set_option autoImplicit false

namespace Audit.A2883s9

def extBinom (n k : ℤ) : ℤ := if k < 0 then 0 else (∏ t ∈ Finset.range k.toNat, (n - (t : ℤ))) / (k.toNat.factorial : ℤ)
def sgnPow (z : ℤ) : ℤ := if z % 2 = 0 then 1 else -1
def Fentry (k : ℤ) (i j : ℕ) : ℤ := if 0 < k then extBinom (k - 1) ((j : ℤ) - (i : ℤ) - 1) else if i < j then sgnPow ((j : ℤ) - (i : ℤ)) * extBinom (-k - 1 + (j : ℤ) - (i : ℤ)) (-k - 1) else sgnPow ((i : ℤ) - (j : ℤ) - k) * extBinom ((i : ℤ) - (j : ℤ) - 1) (-k)
def claim_1 : Prop := ∀ (k : ℤ), (∀ (i j i' j' : ℕ), (i : ℤ) - (j : ℤ) = (i' : ℤ) - (j' : ℤ) → Fentry k i j = Fentry k i' j') ∧ (0 < k → ∀ i j : ℕ, j ≤ i → Fentry k i j = 0) ∧ (∀ i j : ℕ, Fentry 0 i j = extBinom (-1) ((i : ℤ) - (j : ℤ))) ∧ (∀ i j : ℕ, i < j → Fentry 0 i j = 0) ∧ (∀ i : ℕ, Fentry 0 i i = 1)

end Audit.A2883s9
