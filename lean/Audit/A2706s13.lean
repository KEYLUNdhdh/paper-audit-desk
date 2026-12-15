import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s13

def singerShift {m : Nat} (X : Set (ZMod m)) : Set (ZMod m) :=
  {y | ∃ x ∈ X, y = x + 1}

def claim_1 : Prop :=
  ∀ (q n k m : Nat) (X : Set (ZMod m)),
    m = q ^ n - 1 →
    Set.ncard X = q ^ k - 1 →
    singerShift X = {y | ∃ x ∈ X, y = x + 1}

end Audit.A2706s13
