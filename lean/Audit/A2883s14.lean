import Mathlib

set_option autoImplicit false

namespace Audit.A2883s14

def gbinom (n k : ℤ) : ℤ :=
  if k < 0 then 0
  else if 0 ≤ n then (Nat.choose n.toNat k.toNat : ℤ)
  else (-1 : ℤ) ^ k.toNat

def Fk (k : ℤ) (i j : ℕ) : ℤ :=
  if 0 < k then gbinom (k - 1) ((j : ℤ) - i - 1)
  else if i < j then
    (-1 : ℤ) ^ (j - i) * gbinom (-k - 1 + ((j : ℤ) - i)) (-k - 1)
  else
    (-1 : ℤ) ^ (((i : ℤ) - j - k).toNat) * gbinom ((i : ℤ) - j - 1) (-k)

def claim_1 : Prop :=
  ∀ k : ℤ,
    (0 < k →
      (∀ i j i' j' : ℕ, (j : ℤ) - i = (j' : ℤ) - i' → Fk k i j = Fk k i' j') ∧
      (∀ j : ℕ, Fk k 0 j = gbinom (k - 1) ((j : ℤ) - 1)) ∧
      (∀ i : ℕ, Fk k i 0 = 0)) ∧
    (k < 0 →
      (∀ i j i' j' : ℕ, (j : ℤ) - i = (j' : ℤ) - i' → Fk k i j = Fk k i' j') ∧
      (∀ i : ℕ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        Fk k i 0 = s * gbinom (-k) (i : ℤ)) ∧
      (∀ j : ℕ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        Fk k 0 j = s * gbinom (-k - 1 + (j : ℤ)) (-k - 1)))

end Audit.A2883s14
