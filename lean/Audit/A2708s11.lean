import Mathlib

set_option autoImplicit false

namespace Audit.A2708s11

structure GraphProcess (α : Type) where
  edge : Nat → α → α → Prop
  geCount : Nat → Nat → Nat

def EdgeAddition {α : Type} (P : GraphProcess α) (m r : Nat) : Prop :=
  ∀ x y, P.edge m x y → P.edge r x y

def claim_1 : Prop :=
  ∀ {α : Type} (P : GraphProcess α) (m r : Nat) (k : Nat),
    EdgeAddition P m r → P.geCount m k ≤ P.geCount r k

end Audit.A2708s11
