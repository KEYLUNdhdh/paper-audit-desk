import Mathlib

set_option autoImplicit false

namespace Audit.A2824s10

noncomputable def DeltaF (X : Type) [MetricSpace X] (f : X → ℝ) : Prop :=
  ∀ x y, dist x y ≤ f x + f y

noncomputable def EF (X : Type) [MetricSpace X] (f : X → ℝ) : Prop :=
  DeltaF X f ∧ ∀ x, f x = ⨆ y, dist x y - f y

noncomputable def supDiffF (X : Type) (f g : X → ℝ) : ℝ := ⨆ x, |f x - g x|

noncomputable def claim_1 : Prop :=
  ∀ (X X' : Type) [MetricSpace X] [MetricSpace X'] (iEmb : X → X'),
    (∀ x y, dist (iEmb x) (iEmb y) = dist x y) →
    (∃ h : (X → ℝ) → (X' → ℝ),
      (∀ f, EF X f → EF X' (h f)) ∧
      (∀ f g, EF X f → EF X g →
        supDiffF X' (h f) (h g) = supDiffF X f g) ∧
      (∀ f, EF X f → ∀ x, h f (iEmb x) = f x)) ∧
    (∀ (g : X → ℝ) (f' : X' → ℝ), EF X g → EF X' f' →
      ∃ g' : X' → ℝ, EF X' g' ∧ (∀ x, g' (iEmb x) = g x) ∧
        supDiffF X' g' f' = supDiffF X g (fun x => f' (iEmb x)))

end Audit.A2824s10
