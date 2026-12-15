import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s10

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

def claim_1 : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (∀ i j : ℕ, i < r → j < r →
      (i < j → Aentry r i j = 0) ∧ (j ≤ i → Aentry r i j = (-1 : ℤ) ^ (i - j))) ∧
    (∀ a b : ℕ, a < Nat.choose r 2 → b < Nat.choose r 2 →
      Aentry r (r + a) (r + b) = Aentry (r - 1) a b)

end Audit.A2883s10
