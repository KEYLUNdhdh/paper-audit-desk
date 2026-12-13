import Mathlib

set_option autoImplicit false

namespace Audit.A2807s1

def WordLt (X : Type) [LinearOrder X] (u v : List X) : Prop :=
  List.Lex (· < ·) u v

def LyndonWord (X : Type) [LinearOrder X] (u : List X) : Prop :=
  u ≠ [] ∧
    ∀ v w : List X,
      u = v ++ w → v ≠ [] → w ≠ [] → WordLt X u w

def claim_1 : Prop :=
  ∀ (X : Type) [LinearOrder X] [DecidableEq X]
    (alphabet : List X),
    ∀ u : List X,
      (∀ x ∈ u, x ∈ alphabet) →
      u ≠ [] →
      (∀ x : X, u ≠ [x]) →
      LyndonWord X u →
      ∃ u₁ u₂ : List X,
        LyndonWord X u₁ ∧
        LyndonWord X u₂ ∧
        WordLt X u₁ u₂ ∧
        u = u₁ ++ u₂

end Audit.A2807s1
