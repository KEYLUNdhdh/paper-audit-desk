import Mathlib

set_option autoImplicit false

namespace Audit.A2708s13

structure GraphProcess (α : Type) where
  edge : Nat → α → α → Prop
  geCount : Nat → Nat → Nat

def claim_1 : Prop :=
  ∀ {α : Type} (P : GraphProcess α) (k : Nat) (B : Nat),
    2 ≤ B → P.geCount k ≥ P.geCount (B * k)

end Audit.A2708s13
