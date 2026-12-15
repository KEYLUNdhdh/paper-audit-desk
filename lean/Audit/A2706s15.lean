import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s15

def cyclotomicCoset {m : Nat} (q n : Nat) (x : ZMod m) : Set (ZMod m) :=
  {y | ∃ i : Nat, i < n ∧ y = (q ^ i) • x}

def claim_1 : Prop :=
  ∀ (q n k m : Nat) (x : ZMod m),
    m = q ^ n - 1 →
    (q • x) ∈ cyclotomicCoset q n x ∧
    cyclotomicCoset q n (q • x) = cyclotomicCoset q n x

end Audit.A2706s15
