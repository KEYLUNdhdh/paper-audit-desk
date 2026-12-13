import Mathlib

set_option autoImplicit false

namespace Audit.A2824s3

def IsEmbeddingMap {α β : Type} [MetricSpace α] [MetricSpace β] (f : α → β) : Prop :=
  ∀ a b : α, dist (f a) (f b) = dist a b

def IsInjectiveMetric (Y : Type) [MetricSpace Y] : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A → Y),
    LipschitzWith 1 f → ∃ g : B → Y, LipschitzWith 1 g ∧ ∀ a : A, g a = f a

def IsAbsoluteRetract (X : Type) [MetricSpace X] : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (i : X → Y), IsEmbeddingMap i →
    ∃ r : Y → X, LipschitzWith 1 r ∧ ∀ x : X, r (i x) = x

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X], IsInjectiveMetric X ↔ IsAbsoluteRetract X

end Audit.A2824s3
