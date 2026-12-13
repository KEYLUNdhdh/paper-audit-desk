import Mathlib

set_option autoImplicit false

namespace Audit.A2824s12

noncomputable def InjMet (X : Type) [MetricSpace X] : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A → X),
    (∀ a a' : A, dist (f a) (f a') ≤ dist (a : B) (a' : B)) →
    ∃ g : B → X, (∀ a : A, g (a : B) = f a) ∧
      ∀ b b' : B, dist (g b) (g b') ≤ dist b b'

noncomputable def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X], InjMet X →
    ∃ gam : X → X → unitInterval → X,
      (∀ x y, gam x y 0 = x) ∧
      (∀ x y, gam x y 1 = y) ∧
      (∀ (x y : X) (s t : unitInterval), (s : ℝ) ≤ (t : ℝ) →
        dist (gam x y s) (gam x y t) = ((t : ℝ) - (s : ℝ)) * dist x y) ∧
      (∀ (x y x' y' : X) (t : unitInterval),
        dist (gam x y t) (gam x' y' t) ≤
          (1 - (t : ℝ)) * dist x x' + (t : ℝ) * dist y y') ∧
      (∀ (x y : X) (t : unitInterval),
        gam x y t = gam y x (unitInterval.symm t)) ∧
      (∀ (L : X ≃ᵢ X) (x y : X) (t : unitInterval),
        L (gam x y t) = gam (L x) (L y) t)

end Audit.A2824s12
