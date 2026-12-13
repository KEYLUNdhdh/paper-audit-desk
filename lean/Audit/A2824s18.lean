import Mathlib

set_option autoImplicit false

namespace Audit.A2824s18

structure MetricSpace (α : Type) where
  dist : α → α → ℝ
  dist_nonneg : ∀ x y, 0 ≤ dist x y
  dist_self : ∀ x, dist x x = 0
  dist_symm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

def Interval {α : Type} (d : MetricSpace α) (x y v : α) : Prop :=
  d.dist x v + d.dist v y = d.dist x y

def Cone {α : Type} (d : MetricSpace α) (x v y : α) : Prop :=
  Interval d x y v

def Delta {α : Type} (d : MetricSpace α) (f : α → ℝ) : Prop :=
  ∀ x y, d.dist x y ≤ f x + f y

def EdgeSet {α : Type} (d : MetricSpace α) (f : α → ℝ) (x y : α) : Prop :=
  f x + f y = d.dist x y

def claim_1 : Prop :=
  ∀ (α : Type) (d : MetricSpace α) (f : α → ℝ)
    (x y xbar ybar : α),
    Delta d f → EdgeSet d f x y → EdgeSet d f xbar ybar →
      ((d.dist x y + d.dist xbar ybar ≤
          d.dist x ybar + d.dist xbar y) ∨
       (∃ v, Cone d x y v ∧ Cone d xbar ybar v) ∨
       (∃ v, Interval d x ybar v ∧ Interval d xbar y v) ∨
       (∃ v, Interval d x y v ∧ Interval d xbar ybar v ∧
          (∀ w, Cone d x v w ↔ Cone d xbar v w))) →
      EdgeSet d f x ybar ∧ EdgeSet d f xbar y

end Audit.A2824s18
