import Mathlib

set_option autoImplicit false

namespace Audit.A2883s10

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

def Ar : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | (r + 1), i, j =>
      if i < r + 1 ∧ j < r + 1 then Fk 0 i j
      else if r + 1 ≤ i ∧ r + 1 ≤ j then Ar r (i - (r + 1)) (j - (r + 1))
      else 0

def claim_1 : Prop :=
  ∀ r : ℕ,
    (∀ i j : ℕ, i < r + 1 → j < r + 1 → Ar (r + 1) i j = Fk 0 i j) ∧
    (∀ i j : ℕ, i < r → j < r →
      (i < j → Ar (r + 1) i j = 0) ∧
      (j ≤ i → Ar (r + 1) i j = (-1 : ℤ) ^ (i - j))) ∧
    (∀ i j : ℕ, Ar (r + 1) (r + 1 + i) (r + 1 + j) = Ar r i j) ∧
    (Nat.choose (r + 1) 2 = Nat.choose r 2 + r)

end Audit.A2883s10
