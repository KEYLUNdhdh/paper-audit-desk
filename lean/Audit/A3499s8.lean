import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s8

def claim_1 : Prop :=
  ∀ (α : Type) [LinearOrder α] (Ptt : Nat → α) (C : α → Nat)
    (rank : α → Nat → Nat) (i m begI finI begJ finJ : Nat),
    1 ≤ i → i ≤ m →
    begJ = rank (Ptt (i - 1)) (begI - 1) + (C (Ptt (i + 1)) + 1) ∧
    finJ = rank (Ptt (i - 1)) finI + C (Ptt (i + 1))

end Audit.A3499s8
