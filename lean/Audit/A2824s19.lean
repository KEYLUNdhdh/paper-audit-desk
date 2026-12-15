import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s19

def coneSet {X : Type} [MetricSpace X] (x v : X) : Set X :=
  {y | dist x v + dist v y = dist x y}

def edgeSetOf {X : Type} [MetricSpace X] (f : X → ℝ) : Set (X × X) :=
  {p | f p.1 + f p.2 = dist p.1 p.2}

def dirSpace {X : Type} [MetricSpace X] (A : Set (X × X)) : Submodule ℝ (X → ℝ) where
  carrier := {u | ∀ x y, (x, y) ∈ A → u x + u y = 0}
  add_mem' := by
    intro a b ha hb x y hxy
    have h1 : a x + a y = 0 := ha x y hxy
    have h2 : b x + b y = 0 := hb x y hxy
    simp only [Pi.add_apply]
    linarith
  zero_mem' := by
    intro x y hxy
    simp only [Pi.zero_apply, add_zero]
  smul_mem' := by
    intro c a ha x y hxy
    have h1 : a x + a y = 0 := ha x y hxy
    simp only [Pi.smul_apply, smul_eq_mul]
    calc c * a x + c * a y = c * (a x + a y) := by ring
      _ = c * 0 := by rw [h1]
      _ = 0 := by simp

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] (k : ℕ),
    (∀ (I : Type) (x y : I → X),
      (∀ i j, i ≠ j → Disjoint (coneSet (x i) (y i)) (coneSet (x j) (y j))) →
      Cardinal.mk I ≤ (k : Cardinal)) →
    ∀ A : Set (X × X),
      (∃ f : X → ℝ,
        (∀ a b, dist a b ≤ f a + f b) ∧
        (∀ a, ∃ b, f a + f b = dist a b) ∧
        edgeSetOf f = A) →
      2 * Module.rank ℝ (dirSpace A) ≤ (k : Cardinal)

end Audit.A2824s19
