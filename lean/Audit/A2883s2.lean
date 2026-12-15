import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s2

def binom : ℤ → ℤ → ℤ := fun n k =>
  if h : k < 0 then 0
  else (Finset.range (Int.toNat k)).prod (fun i => n - (i : ℤ)) / (Nat.factorial (Int.toNat k) : ℤ)

def claim_1 : Prop := ∀ n k : ℤ, binom n k = binom (n - 1) k + binom (n - 1) (k - 1)

end Audit.A2883s2
