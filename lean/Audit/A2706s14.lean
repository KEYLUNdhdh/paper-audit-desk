import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s14

def frobeniusShift {m : Nat} (q : Nat) (X : Set (ZMod m)) : Set (ZMod m) :=
  {y | ∃ x ∈ X, y = q • x}

def claim_1 : Prop :=
  ∀ (q n k m : Nat) (X : Set (ZMod m)),
    m = q ^ n - 1 →
    Set.ncard X = q ^ k - 1 →
    frobeniusShift q X = {y | ∃ x ∈ X, y = q • x}

end Audit.A2706s14
