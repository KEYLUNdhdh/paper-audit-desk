import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2807s1

def isLyndonWord {α : Type*} [LinearOrder α] (u : List α) : Prop :=
  u ≠ [] ∧ ∀ v w : List α, v ≠ [] → w ≠ [] → u = v ++ w → u < w

def claim_1 : Prop :=
  ∀ {α : Type*} [LinearOrder α] (u : List α),
    (∀ a : α, u ≠ [a]) →
    (isLyndonWord u ↔
      ∃ u₁ u₂ : List α, isLyndonWord u₁ ∧ isLyndonWord u₂ ∧ u₁ < u₂ ∧ u = u₁ ++ u₂)

end Audit.A2807s1
