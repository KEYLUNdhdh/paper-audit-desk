import Mathlib

set_option autoImplicit false

namespace Audit.A2708s16

structure SizeProcess (α : Type) where
  vertices : Finset α
  leCount : Nat → Nat → Nat
  geCount : Nat → Nat → Nat

def claim_1 : Prop :=
  ∀ (n : Nat) (P : SizeProcess (Fin n)) (k : Nat),
    P.leCount k + P.geCount (k + 1) = P.vertices.card

end Audit.A2708s16
