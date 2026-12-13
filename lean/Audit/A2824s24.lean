import Mathlib

set_option autoImplicit false

namespace Audit.A2824s24

def IntervalSet (X : Type) [MetricSpace X] (x y : X) : Set X :=
  {v | dist x v + dist v y = dist x y}

def ConeSet (X : Type) [MetricSpace X] (x v : X) : Set X :=
  {y | v ∈ IntervalSet X x y}

def HausdorffLE (X : Type) [MetricSpace X] (s t : Set X) (β : ℝ) : Prop :=
  (∀ v ∈ s, ∀ ε : ℝ, 0 < ε → ∃ w ∈ t, dist v w ≤ β + ε) ∧
  (∀ w ∈ t, ∀ ε : ℝ, 0 < ε → ∃ v ∈ s, dist v w ≤ β + ε)

def DiscretelyGeodesic (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ k : ℕ, dist x y = (k : ℝ) ∧ ∃ γ : ℕ → X,
    γ 0 = x ∧ γ k = y ∧
    ∀ i j : ℕ, i ≤ k → j ≤ k → dist (γ i) (γ j) = |(i : ℝ) - (j : ℝ)|

def BetaStable (X : Type) [MetricSpace X] (β : ℝ) : Prop :=
  0 ≤ β ∧ ∀ x y y' : X, dist y y' = 1 →
    HausdorffLE X (IntervalSet X x y) (IntervalSet X x y') β

def IsDeltaFn (X : Type) [MetricSpace X] (f : X → ℝ) : Prop :=
  ∀ x y : X, dist x y ≤ f x + f y

def AfSet (X : Type) [MetricSpace X] (f : X → ℝ) : Set (Set X) :=
  {s | ∃ x y : X, s = {x, y} ∧ f x + f y = dist x y}

def ExSet (X : Type) [MetricSpace X] : Set (X → ℝ) :=
  {f | IsDeltaFn X f ∧ ∀ x : X, ∃ y : X, f x + f y = dist x y}

def AdmissibleSet (X : Type) [MetricSpace X] (A : Set (Set X)) : Prop :=
  ∃ f ∈ ExSet X, AfSet X f = A

noncomputable def HDir (X : Type) [MetricSpace X] (A : Set (Set X)) :
    Submodule ℝ (X → ℝ) where
  carrier := {g | ∀ x y : X, {x, y} ∈ A → g x + g y = 0}
  add_mem' := by
    intro g h hg hh x y hxy
    have h1 := hg x y hxy
    have h2 := hh x y hxy
    simp only [Pi.add_apply]
    linarith
  zero_mem' := by
    intro x y hxy
    simp
  smul_mem' := by
    intro c g hg x y hxy
    have h1 := hg x y hxy
    simp only [Pi.smul_apply, smul_eq_mul]
    have h2 : c * (g x + g y) = 0 := by rw [h1]; simp
    linarith [h2]

noncomputable def RankOf (X : Type) [MetricSpace X] (A : Set (Set X)) : ℕ∞ :=
  @ite ℕ∞ (FiniteDimensional ℝ (HDir X A)) (Classical.propDecidable _)
    ((Module.finrank ℝ (HDir X A) : ℕ) : ℕ∞) ⊤

def PointedCones (X : Type) [MetricSpace X] (B : Set X) : Set (X × Set X) :=
  {p | ∃ v ∈ B, ∃ x : X, p = (v, ConeSet X x v)}

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] (β : ℝ),
    DiscretelyGeodesic X → BetaStable X β →
    (∀ s : Set X, Bornology.IsBounded s → s.Finite) →
    ∀ (z : X) (α : ℝ), 0 < α →
    let B : Set X := Metric.closedBall z (2 * α * β)
    (PointedCones X B).Finite ∧
    (∀ f ∈ ExSet X, f z ≤ α → 2 * RankOf X (AfSet X f) ≤ (Nat.card (PointedCones X B) : ℕ∞)) ∧
    (∀ f ∈ ExSet X, f z ≤ α → RankOf X (AfSet X f) = 0 →
      Cardinal.mk {A : Set (Set X) // AdmissibleSet X A ∧ A ⊆ AfSet X f ∧ RankOf X A = 1} ≤
        (2 : Cardinal) ^ Cardinal.mk (PointedCones X B))

end Audit.A2824s24
