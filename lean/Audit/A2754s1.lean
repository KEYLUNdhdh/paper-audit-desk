import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2754s1

def IntervalRepOf {V : Type*} (G : SimpleGraph V) (l r : V → ℝ) : Prop :=
  (∀ v, l v ≤ r v) ∧ ∀ v w, v ≠ w → (G.Adj v w ↔ ∃ x : ℝ, l v ≤ x ∧ x ≤ r v ∧ l w ≤ x ∧ x ≤ r w)

def IsIntervalGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ l r : V → ℝ, IntervalRepOf G l r

def IsUnitIntervalGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ l r : V → ℝ, IntervalRepOf G l r ∧ ∃ c : ℝ, ∀ v, r v - l v = c

def IsProperIntervalGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ l r : V → ℝ, IntervalRepOf G l r ∧ ∀ v w, ¬ (Set.Icc (l w) (r w) < Set.Icc (l v) (r v))

def HasNoInducedK13 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ o x y z : V, o ≠ x ∧ o ≠ y ∧ o ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z →
    ¬ (G.Adj o x ∧ G.Adj o y ∧ G.Adj o z ∧ ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z)

def IsIntervalGraphWithNoInducedK13 {V : Type*} (G : SimpleGraph V) : Prop :=
  IsIntervalGraph G ∧ HasNoInducedK13 G

def claim_1 : Prop :=
  ∀ {V : Type*} (G : SimpleGraph V),
    (IsUnitIntervalGraph G ↔ IsIntervalGraphWithNoInducedK13 G) ∧
    (IsIntervalGraphWithNoInducedK13 G ↔ IsProperIntervalGraph G)

end Audit.A2754s1
