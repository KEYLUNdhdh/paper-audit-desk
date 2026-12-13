import Mathlib

set_option autoImplicit false

namespace Audit.A2824s8

noncomputable def supDist {X : Type} (f g : X -> Real) : Real :=
  ⨆ x, |f x - g x|

abbrev EXFun (X : Type) [MetricSpace X] :=
  {f : X -> Real // (∀ x y, dist x y ≤ f x + f y) ∧
    ∀ g : X -> Real, (∀ x y, dist x y ≤ g x + g y) -> (∀ x, g x ≤ f x) -> g = f}

def EXVal {X : Type} [MetricSpace X] (f : EXFun X) : X -> Real := f.1

def eMap {X : Type} [MetricSpace X] (y : X) : EXFun X :=
  ⟨fun x => dist x y,
    by
      constructor
      · intro x z
        calc dist x z ≤ dist x y + dist y z := dist_triangle x y z
          _ = dist x y + dist z y := by rw [dist_comm y z]
      · intro g hg hle
        funext x
        apply le_antisymm
        · exact hle x
        · have hy : g y ≤ 0 := by
            have h := hle y
            simpa using h
          have h := hg x y
          linarith⟩

def InjFun {X Y : Type} (val : Y -> X -> Real) : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A -> Y),
    (∀ a a', supDist (val (f a)) (val (f a')) ≤ dist (a : B) (a' : B)) ->
    ∃ fbar : B -> Y,
      (∀ b b', supDist (val (fbar b)) (val (fbar b')) ≤ dist b b') ∧
      ∀ a : A, fbar a = f a

def EssentialFun {X Y : Type} [MetricSpace X] (val : Y -> X -> Real) (e : X -> Y) : Prop :=
  ∀ (Z : Type) [MetricSpace Z] (h : Y -> Z),
    (∀ p q, dist (h p) (h q) ≤ supDist (val p) (val q)) ->
    (∀ a b, dist (h (e a)) (h (e b)) = dist a b) ->
    ∀ p q, dist (h p) (h q) = supDist (val p) (val q)

def IsInjStd (Y : Type) [MetricSpace Y] : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A -> Y),
    (∀ a a', dist (f a) (f a') ≤ dist (a : B) (a' : B)) ->
    ∃ fbar : B -> Y,
      (∀ b b', dist (fbar b) (fbar b') ≤ dist b b') ∧
      ∀ a : A, fbar a = f a

def EssentialStd {X Y : Type} [MetricSpace X] [MetricSpace Y] (i : X -> Y) : Prop :=
  ∀ (Z : Type) [MetricSpace Z] (h : Y -> Z),
    (∀ p q, dist (h p) (h q) ≤ dist p q) ->
    (∀ a b, dist (h (i a)) (h (i b)) = dist a b) ->
    ∀ p q, dist (h p) (h q) = dist p q

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X],
    ((∀ L : EXFun X -> EXFun X,
        (∀ p q, supDist (EXVal (L p)) (EXVal (L q)) ≤ supDist (EXVal p) (EXVal q)) ->
        (∀ y, L (eMap y) = eMap y) ->
        ∀ p, L p = p) ∧
     (InjFun (EXVal (X := X)) ∧ EssentialFun (EXVal (X := X)) (eMap (X := X))) ∧
     (∀ (Y : Type) [MetricSpace Y] (i : X -> Y),
        (∀ a b, dist (i a) (i b) = dist a b) ->
        (IsInjStd Y ∧ EssentialStd i) ->
        ∃! I : EXFun X -> Y,
          (∀ p q, dist (I p) (I q) = supDist (EXVal p) (EXVal q)) ∧
          ∀ x, I (eMap x) = i x))

end Audit.A2824s8
