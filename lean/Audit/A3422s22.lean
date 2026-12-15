import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s22

def FinitaryOperation (D : Type) := Nat → D → D

structure CloneSystem (D : Type) where
  Clone : Type
  Closed : Clone → Prop
  Order : Clone → Clone → Prop
  Member : Clone → FinitaryOperation D → Prop
  Generated : Clone → FinitaryOperation D → Clone
  order_refl : ∀ C, Order C C
  order_trans : ∀ A B C, Order A B → Order B C → Order A C
  generated_closed : ∀ C f, Closed (Generated C f)
  generated_above : ∀ C f, Order C (Generated C f)
  generated_contains : ∀ C f, Member (Generated C f) f
  generated_contains_old : ∀ C f g, Member C g → Member (Generated C f) g
  generated_least : ∀ C f E,
    Closed E →
    (∀ g, Member C g → Member E g) →
    Member E f →
    Order (Generated C f) E

def MinimalAbove {D : Type} (S : CloneSystem D) (C N : S.Clone) : Prop :=
  S.Closed C ∧
  S.Closed N ∧
  S.Order C N ∧
  ¬S.Order N C ∧
  ∀ R, S.Closed R → S.Order C R → ¬S.Order R C → S.Order R N → R = N

def claim_1 : Prop :=
  ∀ (D : Type) (S : CloneSystem D) (C N : S.Clone),
    MinimalAbove S C N →
      ∃ f : FinitaryOperation D,
        ¬S.Member C f ∧ S.Generated C f = N

end Audit.A3422s22
