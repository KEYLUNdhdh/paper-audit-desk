import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s24

def intervalSet {X : Type} [MetricSpace X] (x y : X) : Set X :=
  {v | dist x v + dist v y = dist x y}

def coneSet {X : Type} [MetricSpace X] (x v : X) : Set X :=
  {y | dist x v + dist v y = dist x y}

def discretelyGeodesicSpace (X : Type) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ n : ℕ, dist x y = n) ∧
    ∀ x y : X, ∃ n : ℕ, dist x y = n ∧ ∃ γ : Fin (n + 1) → X,
      γ ⟨0, by omega⟩ = x ∧ γ (Fin.last n) = y ∧
        ∀ i k : Fin (n + 1), dist (γ i) (γ k) = |(i.val : ℝ) - (k.val : ℝ)|

def stableIntervals {X : Type} [MetricSpace X] (β : ℝ) : Prop :=
  ∀ x y y' : X, dist y y' = 1 →
    (∀ v ∈ intervalSet x y, ∃ v' ∈ intervalSet x y', dist v v' ≤ β) ∧
      ∀ v ∈ intervalSet x y', ∃ v' ∈ intervalSet x y, dist v v' ≤ β

def dSet {X : Type} [MetricSpace X] : Set (X → ℝ) :=
  {f | ∀ x y : X, dist x y ≤ f x + f y}

def edgeSetOf {X : Type} [MetricSpace X] (f : X → ℝ) : Set (X × X) :=
  {(x, y) | f x + f y = dist x y}

def ePrimeSet {X : Type} [MetricSpace X] : Set (X → ℝ) :=
  {f ∈ dSet | ∀ x : X, ∃ y : X, f x + f y = dist x y}

def admissibleSet {X : Type} [MetricSpace X] (A : Set (X × X)) : Prop :=
  ∃ f : X → ℝ, f ∈ ePrimeSet ∧ A = edgeSetOf f

inductive APath {X : Type} (A : Set (X × X)) : ℕ → X → X → Prop
  | zero {x : X} : APath A 0 x x
  | succ {n : ℕ} {x y z : X} : APath A n x y → ((y, z) ∈ A ∨ (z, y) ∈ A) → APath A (n + 1) x z

def evenComponent {X : Type} (A : Set (X × X)) (s : Set X) : Prop :=
  (∃ x : X, s = {y | ∃ n : ℕ, APath A n x y}) ∧
    ∀ x ∈ s, ∀ n : ℕ, Odd n → ¬ APath A n x x

noncomputable def rankOf {X : Type} [MetricSpace X] (A : Set (X × X)) : ℕ :=
  Nat.card {s : Set X // evenComponent A s}

def pointedConeSet {X : Type} [MetricSpace X] (B : Set X) : Type :=
  {p : X × Set X // p.1 ∈ B ∧ ∃ x : X, p.2 = coneSet x p.1}

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] (β : ℝ), 0 ≤ β →
    discretelyGeodesicSpace X → @stableIntervals X _ β →
    (∀ s : Set X, Bornology.IsBounded s → s.Finite) →
    ∀ (z : X) (alpha : ℝ), 0 < alpha →
    ∀ B : Set X, B = Metric.closedBall z (2 * alpha * β) →
    Finite (pointedConeSet B) ∧
      (∀ f : X → ℝ, f ∈ ePrimeSet → f z ≤ alpha →
        (rankOf (edgeSetOf f) : ℝ) ≤ (1 / 2) * (Nat.card (pointedConeSet B) : ℝ)) ∧
      (∀ f : X → ℝ, f ∈ ePrimeSet → f z ≤ alpha → rankOf (edgeSetOf f) = 0 →
        Nat.card {A : Set (X × X) // admissibleSet A ∧ A ⊆ edgeSetOf f ∧ rankOf A = 1} ≤
          2 ^ Nat.card (pointedConeSet B))

end Audit.A2824s24
