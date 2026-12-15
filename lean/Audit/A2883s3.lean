import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s3

def binomZ (n k : ℤ) : ℤ :=
  if k < 0 then 0 else (∏ t ∈ Finset.range k.toNat, (n - (t : ℤ))) / ((Nat.factorial k.toNat : ℕ) : ℤ)

def FkMat (k : ℤ) (i j : ℕ) : ℤ :=
  if 0 < k then binomZ (k - 1) ((j : ℤ) - (i : ℤ) - 1)
  else if i < j then (-1 : ℤ) ^ (j - i) * binomZ (-k - 1 + (j : ℤ) - (i : ℤ)) (-k - 1)
  else (-1 : ℤ) ^ (((i : ℤ) - (j : ℤ) - k).toNat) * binomZ ((i : ℤ) - (j : ℤ) - 1) (-k)

def claim_1 : Prop :=
  ∀ k : ℤ, ∀ i j : ℕ, FkMat k i j = FkMat (k - 1) i j + FkMat (k - 1) (i + 1) j

end Audit.A2883s3
