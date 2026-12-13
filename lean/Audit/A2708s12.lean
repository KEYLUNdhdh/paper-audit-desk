import Mathlib

set_option autoImplicit false

namespace Audit.A2708s12

structure GraphProcess (α : Type) where
  edge : Nat → α → α → Prop
  leCount : Nat → Nat → Nat

def EdgeAddition {α : Type} (P : GraphProcess α) (m r : Nat) : Prop :=
  ∀ x y, P.edge m x y → P.edge r x y

def claim_1 : Prop :=
  ∀ {α : Type} (P : GraphProcess α) (m r : Nat) (k : Nat),
    EdgeAddition P m r → P.leCount r k ≤ P.leCount m k

end Audit.A2708s12
