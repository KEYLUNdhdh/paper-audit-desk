import Mathlib

set_option autoImplicit false

namespace Audit.A2817s1

def WeylGroup := Type

structure RootSystem (R : Type) (W : Type) where
  add : R → R → R
  positive : Set R
  shortPositive : Set R
  action : W → R → R
  shortWeyl : Set W
  complexSimpleLieAlgebra : Prop
  shortPositiveGeneratedByShortSimpleRoots : Prop

def claim_1 : Prop :=
  ∀ (R W : Type) (sys : RootSystem R W),
    sys.complexSimpleLieAlgebra →
    sys.shortPositiveGeneratedByShortSimpleRoots →
    (∀ α, α ∈ sys.positive → α ∈ sys.shortPositive → False) →
    ∀ α, α ∈ sys.positive → α ∉ sys.shortPositive →
      ∀ w, w ∈ sys.shortWeyl →
        sys.action w α ∈ sys.positive ∧ sys.action w α ∉ sys.shortPositive

end Audit.A2817s1
