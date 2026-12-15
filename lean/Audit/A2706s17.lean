import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s17

def differenceRepresentations {m : Nat} (a : ZMod m) :
    Set (ZMod m × ZMod m) :=
  {p | p.1 - p.2 = a ∧ p.1 ≠ p.2}

def listedRepresentations {m : Nat} (a : ZMod m) :
    Set (ZMod m × ZMod m) :=
  Set.range (fun i : ZMod m => (a + i, i))

def claim_1 : Prop :=
  ∀ (n k : Nat) (a : ZMod (2 ^ n - 1)),
    n ≥ 2 ∧ k ≥ 2 ∧ Nat.Coprime k n →
    a ≠ 0 →
    differenceRepresentations a = listedRepresentations a ∧
    Set.ncard (differenceRepresentations a) = 2 ^ n - 1

end Audit.A2706s17
