import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2754s2

def IsSemiorder (α : Type) (lt : α → α → Prop) : Prop :=
  ∃ f : α → ℝ, ∀ x y : α, lt x y ↔ f x + 1 < f y
def IsIntervalOrder (α : Type) (lt : α → α → Prop) : Prop :=
  ∃ lo hi : α → ℝ, (∀ x : α, lo x ≤ hi x) ∧ ∀ x y : α, lt x y ↔ hi x < lo y
def IsUnitIntervalOrder (α : Type) (lt : α → α → Prop) : Prop :=
  ∃ lo hi : α → ℝ, (∀ x : α, hi x - lo x = 1) ∧ ∀ x y : α, lt x y ↔ hi x < lo y
def IsProperIntervalOrder (α : Type) (lt : α → α → Prop) : Prop :=
  ∃ lo hi : α → ℝ, (∀ x : α, lo x ≤ hi x) ∧ (∀ x y : α, lt x y ↔ hi x < lo y) ∧ ∀ x y : α, ¬ (lo x ≤ lo y ∧ hi y ≤ hi x ∧ (lo x < lo y ∨ hi y < hi x))
def ContainsOnePlusThree (α : Type) (lt : α → α → Prop) : Prop :=
  ∃ a b c d : α, lt a b ∧ lt b c ∧ ¬ lt d a ∧ ¬ lt a d ∧ ¬ lt d b ∧ ¬ lt b d ∧ ¬ lt d c ∧ ¬ lt c d
def claim_1 : Prop :=
  ∀ (α : Type) (lt le : α → α → Prop),
    (∀ x : α, le x x) →
    (∀ x y z : α, le x y → le y z → le x z) →
    (∀ x y : α, le x y → le y x → x = y) →
    (∀ x y : α, lt x y ↔ le x y ∧ ¬ le y x) →
    ((IsUnitIntervalOrder α lt ↔ IsSemiorder α lt) ∧
      (IsSemiorder α lt ↔ (IsIntervalOrder α lt ∧ ¬ ContainsOnePlusThree α lt)) ∧
      ((IsIntervalOrder α lt ∧ ¬ ContainsOnePlusThree α lt) ↔ IsProperIntervalOrder α lt))

end Audit.A2754s2
