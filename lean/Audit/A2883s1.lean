import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s1

noncomputable def binomZ (n : ℤ) (k : ℤ) : ℤ :=
  if h : 0 ≤ k then
    (∏ i ∈ Finset.range k.toNat, (n - (i : ℤ))) / (Nat.factorial k.toNat : ℤ)
  else 0

def claim_1 : Prop := ∀ n k : ℤ, 0 ≤ n → binomZ n k = binomZ n (n - k)

end Audit.A2883s1
