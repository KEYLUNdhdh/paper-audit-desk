import Mathlib

set_option autoImplicit false

namespace Audit.A2824s9

def IsEmbeddingMap {α β : Type} [MetricSpace α] [MetricSpace β] (f : α → β) : Prop :=
  ∀ a b : α, dist (f a) (f b) = dist a b

def IsInjectiveMetric (Y : Type) [MetricSpace Y] : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A → Y),
    LipschitzWith 1 f → ∃ g : B → Y, LipschitzWith 1 g ∧ ∀ a : A, g a = f a

def IsEssential {X Y : Type} [MetricSpace X] [MetricSpace Y] (i : X → Y) : Prop :=
  ∀ (Z : Type) [MetricSpace Z] (h : Y → Z), LipschitzWith 1 h →
    IsEmbeddingMap (h ∘ i) → IsEmbeddingMap h

def IsInjectiveHull {X Y : Type} [MetricSpace X] [MetricSpace Y] (i : X → Y) : Prop :=
  IsEssential i ∧ IsInjectiveMetric Y

def IsMaximalEssential {X Y : Type} [MetricSpace X] [MetricSpace Y] (i : X → Y) : Prop :=
  IsEssential i ∧ ∀ (Z : Type) [MetricSpace Z] (j : Y → Z),
    IsEmbeddingMap j → IsEssential j → Function.Surjective j

def IsMinimalInjective {X Y : Type} [MetricSpace X] [MetricSpace Y] (i : X → Y) : Prop :=
  IsInjectiveMetric Y ∧ ∀ s : Set Y, Set.range i ⊆ s → s ≠ Set.univ →
    ¬ IsInjectiveMetric s

def IsSmallestInjective {X Y : Type} [MetricSpace X] [MetricSpace Y] (i : X → Y) : Prop :=
  IsInjectiveMetric Y ∧ ∀ (Z : Type) [MetricSpace Z] (j : X → Z),
    IsEmbeddingMap j → IsInjectiveMetric Z →
    ∃ h : Y → Z, IsEmbeddingMap h ∧ ∀ x : X, h (i x) = j x

def claim_1 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (i : X → Y), IsEmbeddingMap i →
    (IsInjectiveHull i ↔ IsMaximalEssential i) ∧
    (IsMaximalEssential i ↔ IsMinimalInjective i) ∧
    (IsMinimalInjective i ↔ IsSmallestInjective i)

end Audit.A2824s9
