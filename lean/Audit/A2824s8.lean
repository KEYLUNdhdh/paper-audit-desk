import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s8

structure MetricData (X : Type) where
  d : X → X → ℝ
  d_self : ∀ x : X, d x x = 0
  d_symm : ∀ x y : X, d x y = d y x
  d_nonneg : ∀ x y : X, 0 ≤ d x y
  d_triangle : ∀ x y z : X, d x z ≤ d x y + d y z

def IsometryData {X Y : Type} (mX : MetricData X) (mY : MetricData Y)
    (f : X → Y) : Prop :=
  ∀ x y : X, mX.d x y = mY.d (f x) (f y)

def LipschitzData {X Y : Type} (mX : MetricData X) (mY : MetricData Y)
    (f : X → Y) : Prop :=
  ∀ x y : X, mY.d (f x) (f y) ≤ mX.d x y

def InjectiveMetricSpace {X : Type} (mX : MetricData X) : Prop :=
  ∀ (B : Type) (mB : MetricData B) (A : Type) (mA : MetricData A)
    (i : A → B), IsometryData mA mB i →
    ∀ f : A → X, LipschitzData mA mX f →
      ∃ F : B → X, LipschitzData mB mX F ∧
        ∀ a : A, F (i a) = f a

def EssentialEmbedding {X Y : Type} (mX : MetricData X) (mY : MetricData Y)
    (i : X → Y) : Prop :=
  ∀ (Z : Type) (mZ : MetricData Z) (h : Y → Z),
    LipschitzData mY mZ h →
    IsometryData mX mZ (Function.comp h i) →
    IsometryData mY mZ h

def InjectiveHull {X Y : Type} (mX : MetricData X) (mY : MetricData Y)
    (i : X → Y) : Prop :=
  IsometryData mX mY i ∧
    InjectiveMetricSpace mY ∧
    EssentialEmbedding mX mY i

structure CanonicalInjectiveHull {X : Type} (mX : MetricData X) where
  E : Type
  mE : MetricData E
  e : X → E
  e_isometry : IsometryData mX mE e
  E_injective : InjectiveMetricSpace mE
  e_essential : EssentialEmbedding mX mE e

def claim_1 : Prop :=
  ∀ (X : Type) (mX : MetricData X) (H : CanonicalInjectiveHull mX),
    let E := H.E
    let mE := H.mE
    let e := H.e
    (∀ L : E → E,
      LipschitzData mE mE L →
      (∀ x : X, L (e x) = e x) →
      L = id) ∧
    InjectiveHull mX mE e ∧
    ∀ (Y : Type) (mY : MetricData Y) (i : X → Y),
      InjectiveHull mX mY i →
      ∃! I : E → Y,
        IsometryData mE mY I ∧
        ∀ x : X, I (e x) = i x

end Audit.A2824s8
