import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s20

def InD {Y : Type*} [MetricSpace Y] (f : Y → ℝ) : Prop :=
  ∀ x y : Y, dist x y ≤ f x + f y

def IsExtremal {Y : Type*} [MetricSpace Y] (f : Y → ℝ) : Prop :=
  InD f ∧ ∀ g : Y → ℝ, InD g → (∀ x : Y, g x ≤ f x) → ∀ x : Y, g x = f x

def EType (Y : Type*) [MetricSpace Y] : Type _ :=
  { f : Y → ℝ // IsExtremal f }

def claim_1 : Prop :=
  ∀ (Y : Type*) [MetricSpace Y] (Xs : Set Y), Xs.Nonempty →
    (∀ x y : Y, ∃ z : Y, (dist x y + dist y z = dist x z) ∧ z ∈ Xs) →
    ∃ φ : EType Y → EType { x : Y // x ∈ Xs },
      (∀ (f : EType Y) (x : { x : Y // x ∈ Xs }), (φ f).1 x = f.1 x.1) ∧
      Function.Bijective φ ∧
      ∀ f g : EType Y,
        (⨆ x : Y, |f.1 x - g.1 x|) =
          ⨆ x : { x : Y // x ∈ Xs }, |(φ f).1 x - (φ g).1 x|

end Audit.A2824s20
