import Mathlib

set_option autoImplicit false

namespace Audit.A2824s7

noncomputable def supDist {X : Type} (f g : X -> Real) : Real :=
  ⨆ x, |f x - g x|

abbrev DlFun (X : Type) [MetricSpace X] :=
  {f : X -> Real // (∀ x y, dist x y ≤ f x + f y) ∧ ∀ x y, |f x - f y| ≤ dist x y}

abbrev EXFun (X : Type) [MetricSpace X] :=
  {f : X -> Real // (∀ x y, dist x y ≤ f x + f y) ∧
    ∀ g : X -> Real, (∀ x y, dist x y ≤ g x + g y) -> (∀ x, g x ≤ f x) -> g = f}

def DlVal {X : Type} [MetricSpace X] (f : DlFun X) : X -> Real := f.1

def EXVal {X : Type} [MetricSpace X] (f : EXFun X) : X -> Real := f.1

def InjFun {X Y : Type} (val : Y -> X -> Real) : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A -> Y),
    (∀ a a', supDist (val (f a)) (val (f a')) ≤ dist (a : B) (a' : B)) ->
    ∃ fbar : B -> Y,
      (∀ b b', supDist (val (fbar b)) (val (fbar b')) ≤ dist b b') ∧
      ∀ a : A, fbar a = f a

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X],
    InjFun (DlVal (X := X)) ∧ InjFun (EXVal (X := X))

end Audit.A2824s7
