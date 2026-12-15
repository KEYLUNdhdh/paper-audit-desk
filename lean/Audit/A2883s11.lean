import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s11

noncomputable def binomZ (n k : ℤ) : ℤ :=
  if k < 0 then 0
  else (∏ t ∈ Finset.range k.toNat, (n - (t : ℤ))) / (Nat.factorial k.toNat : ℤ)

noncomputable def Fentry (k : ℤ) (i j : ℕ) : ℤ :=
  if 0 < k then binomZ (k - 1) ((j : ℤ) - (i : ℤ) - 1)
  else if i < j then (-1 : ℤ) ^ (j - i) * binomZ (-k - 1 + (j : ℤ) - (i : ℤ)) (-k - 1)
  else (-1 : ℤ) ^ (i - j + (-k).toNat) * binomZ ((i : ℤ) - (j : ℤ) - 1) (-k)

def offset (r p : ℕ) : ℕ := ∑ t ∈ Finset.range p, (r - t)

def blockAux (r i : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b + 1, p => if i < r - p then p else blockAux r (i - (r - p)) b (p + 1)

def blockOf (r i : ℕ) : ℕ := blockAux r i r 0

noncomputable def Aentry (r i j : ℕ) : ℤ :=
  Fentry ((blockOf r i : ℤ) - (blockOf r j : ℤ)) (i - offset r (blockOf r i)) (j - offset r (blockOf r j))

noncomputable def Amat (r : ℕ) :
    Matrix (Fin (Nat.choose (r + 1) 2)) (Fin (Nat.choose (r + 1) 2)) ℚ :=
  fun i j => (Aentry r i j : ℚ)

def claim_1 : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ∃ A : Matrix (Fin (Nat.choose (r + 1) 2)) (Fin (Nat.choose (r + 1) 2)) ℚ,
      (∀ i j, A i j * A j i = (if i = j then 1 else 0)) ∧
      A.rank = r ∧
      (∀ i j, ∃ n k : ℤ, A i j = (binomZ n k : ℚ) ∨ A i j = -(binomZ n k : ℚ))

end Audit.A2883s11
