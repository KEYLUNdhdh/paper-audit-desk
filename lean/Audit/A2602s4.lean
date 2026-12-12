import Mathlib

set_option autoImplicit false

namespace Audit.A2602s4

def associatedSeq (q m : Nat) (f : (Fin m -> ZMod q) -> ZMod q) : List (ZMod q) :=
  (List.range (q ^ m)).map (fun i => f (fun k => Nat.cast ((i / q ^ k.val) % q)))

def claim_1 : Prop :=
  associatedSeq 3 2 (fun x => x 0) = [0, 1, 2, 0, 1, 2, 0, 1, 2] ∧
  associatedSeq 3 2 (fun x => x 1) = [0, 0, 0, 1, 1, 1, 2, 2, 2] ∧
  associatedSeq 3 2 (fun x => x 0 * x 1 + 1) = [1, 1, 1, 1, 2, 0, 1, 0, 2]

end Audit.A2602s4
