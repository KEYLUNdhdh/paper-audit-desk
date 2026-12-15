import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s9

def gBinom (n k : ℤ) : ℤ :=
  if k < 0 then 0
  else (∏ t ∈ Finset.range k.toNat, (n - (t : ℤ))) / (Nat.factorial k.toNat : ℤ)

def negOnePow (m : ℤ) : ℤ :=
  if Even m then 1 else -1

def Fk (k : ℤ) (i j : ℕ) : ℤ :=
  if 0 < k then gBinom (k - 1) ((j : ℤ) - (i : ℤ) - 1)
  else if i < j then negOnePow ((j : ℤ) - (i : ℤ)) * gBinom (-k - 1 + (j : ℤ) - (i : ℤ)) (-k - 1)
  else negOnePow ((i : ℤ) - (j : ℤ) - k) * gBinom ((i : ℤ) - (j : ℤ) - 1) (-k)

def claim_1 : Prop :=
  (∀ (k : ℤ) (i j i' j' : ℕ), (i : ℤ) - (j : ℤ) = (i' : ℤ) - (j' : ℤ) → Fk k i j = Fk k i' j') ∧
  (∀ (k : ℤ) (i j : ℕ), 0 < k → i ≥ j → Fk k i j = 0) ∧
  (∀ (i j : ℕ), Fk 0 i j = gBinom (-1) ((i : ℤ) - (j : ℤ))) ∧
  (∀ (i j : ℕ), i < j → Fk 0 i j = 0) ∧
  (∀ (i : ℕ), Fk 0 i i = 1)

end Audit.A2883s9
