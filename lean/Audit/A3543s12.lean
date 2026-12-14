import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s12

structure UnitRing where
  carrier : Type
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  zero : carrier
  one : carrier

structure TTFClass (A : UnitRing) where
  underlying : Set A.carrier
  torsionFree : Prop
  products : Prop
  coproducts : Prop
  extensions : Prop
  subobjects : Prop
  quotients : Prop

structure TTFTriple (A : UnitRing) where
  left : TTFClass A
  middle : TTFClass A
  right : TTFClass A

structure IdempotentIdeal (A : UnitRing) where
  underlying : Set A.carrier
  isIdeal : Prop
  idempotent : Prop

structure Recollement (A : UnitRing) where
  identity : Nat

def Recollements (A : UnitRing) : Set (Recollement A) := Set.univ
def TTFTriples (A : UnitRing) : Set (TTFTriple A) := Set.univ
def IdempotentIdeals (A : UnitRing) : Set (IdempotentIdeal A) := Set.univ

def Bijection {X Y : Sort _} (f : X → Y) : Prop := Function.Bijective f

def claim_1 : Prop :=
  ∀ A : UnitRing,
    (∃ f : Recollements A → TTFTriples A, Bijection f) ∧
    (∃ g : Recollements A → IdempotentIdeals A, Bijection g) ∧
    (∃ h : TTFTriples A → IdempotentIdeals A, Bijection h)

end Audit.A3543s12
