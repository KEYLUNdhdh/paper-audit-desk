import Mathlib

set_option autoImplicit false

namespace Audit.A2708s15

structure SizeProcess (α : Type) where
  vertices : Finset α
  exactCount : Nat → Nat → Nat

def claim_1 : Prop :=
  ∀ (n : Nat) (P : SizeProcess (Fin n)) (m : Nat),
    (∑ k : Fin (n + 1), P.exactCount m k.val) = P.vertices.card

end Audit.A2708s15
