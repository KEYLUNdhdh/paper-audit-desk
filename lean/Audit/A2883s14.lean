import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s14

noncomputable def binomZ (n k : ℤ) : ℤ :=
  if k < 0 then 0
  else (∏ t ∈ Finset.range k.toNat, (n - (t : ℤ))) / (Nat.factorial k.toNat : ℤ)

noncomputable def Fentry (k : ℤ) (i j : ℕ) : ℤ :=
  if 0 < k then binomZ (k - 1) ((j : ℤ) - (i : ℤ) - 1)
  else if i < j then (-1 : ℤ) ^ (j - i) * binomZ (-k - 1 + (j : ℤ) - (i : ℤ)) (-k - 1)
  else (-1 : ℤ) ^ (i - j + (-k).toNat) * binomZ ((i : ℤ) - (j : ℤ) - 1) (-k)

def claim_1 : Prop :=
  (∀ k : ℤ, 0 < k →
    (∀ i j i' j' : ℕ, (i : ℤ) - (j : ℤ) = (i' : ℤ) - (j' : ℤ) → Fentry k i j = Fentry k i' j') ∧
    (∀ j : ℕ, Fentry k 0 j = binomZ (k - 1) ((j : ℤ) - 1)) ∧
    (∀ i : ℕ, Fentry k i 0 = 0)) ∧
  (∀ k : ℤ, k < 0 →
    (∀ i j i' j' : ℕ, (i : ℤ) - (j : ℤ) = (i' : ℤ) - (j' : ℤ) → Fentry k i j = Fentry k i' j') ∧
    (∀ i : ℕ, Fentry k i 0 = (-1 : ℤ) ^ (i + (-k).toNat) * binomZ ((i : ℤ) - 1) (-k)) ∧
    (∀ j : ℕ, Fentry k 0 j = (-1 : ℤ) ^ j * binomZ (-k - 1 + (j : ℤ)) (-k - 1)))

end Audit.A2883s14
