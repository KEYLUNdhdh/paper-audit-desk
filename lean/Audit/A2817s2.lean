import Mathlib

set_option autoImplicit false

namespace Audit.A2817s2

def WeylGroup := Type

structure RootSystem (R : Type) (W : Type) where
  add : R → R → R
  positive : Set R
  shortPositive : Set R
  action : W → R → R
  shortWeyl : Set W
  complexSimpleLieAlgebra : Prop
  shortPositiveGeneratedByShortSimpleRoots : Prop
  short : R → Prop
  long : R → Prop

inductive LieType where
  | B (n : Nat)
  | C (n : Nat)
  | F4
  deriving DecidableEq

def claim_1 : Prop :=
  ∀ (R W : Type) (sys : RootSystem R W) (lieType : LieType),
    sys.complexSimpleLieAlgebra →
    sys.shortPositiveGeneratedByShortSimpleRoots →
    ∀ n : Nat,
      (lieType = LieType.B n ∨ lieType = LieType.C n ∨ lieType = LieType.F4) →
      ∀ γ, γ ∈ sys.positive → γ ∉ sys.shortPositive → sys.short γ →
        ∃ α β,
          α ∈ sys.positive ∧ sys.short α ∧
          β ∈ sys.positive ∧ sys.long β ∧
          γ = sys.add α β

end Audit.A2817s2
