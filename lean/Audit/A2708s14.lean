import Mathlib

set_option autoImplicit false

namespace Audit.A2708s14

structure GraphProcess (α : Type) where
  edge : Nat → α → α → Prop
  componentSize : Nat → α → Nat

def claim_1 : Prop :=
  ∀ {α : Type} (P : GraphProcess α) (m : Nat) (x : α),
    1 ≤ P.componentSize m x

end Audit.A2708s14
