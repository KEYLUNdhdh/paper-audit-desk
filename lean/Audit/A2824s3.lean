import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s3

def IsInj (Y : Type) [MetricSpace Y] : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A → Y),
    LipschitzWith 1 f → ∃ g : B → Y, LipschitzWith 1 g ∧ ∀ a : A, g ↑a = f a

def IsALR (X : Type) [MetricSpace X] : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (i : X → Y), Isometry i →
    ∃ r : Y → X, LipschitzWith 1 r ∧ ∀ x : X, r (i x) = x

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X], IsInj X ↔ IsALR X

end Audit.A2824s3
