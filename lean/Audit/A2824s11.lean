import Mathlib

set_option autoImplicit false

namespace Audit.A2824s11

noncomputable def DeltaF (X : Type) [MetricSpace X] (f : X → ℝ) : Prop :=
  ∀ x y, dist x y ≤ f x + f y

noncomputable def EF (X : Type) [MetricSpace X] (f : X → ℝ) : Prop :=
  DeltaF X f ∧ ∀ x, f x = ⨆ y, dist x y - f y

noncomputable def supDiffF (X : Type) (f g : X → ℝ) : ℝ := ⨆ x, |f x - g x|

noncomputable def eFun (X : Type) [MetricSpace X] (y : X) : X → ℝ :=
  fun x => dist x y

noncomputable def precompIsom (X : Type) [MetricSpace X] (L : X ≃ᵢ X) (f : X → ℝ) : X → ℝ :=
  fun x => f (L.symm x)

noncomputable def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X], Nonempty X →
  (∀ (L : X ≃ᵢ X),
    (∀ f, EF X f → EF X (precompIsom X L f)) ∧
    (∀ f g, EF X f → EF X g →
      supDiffF X (precompIsom X L f) (precompIsom X L g) = supDiffF X f g) ∧
    (∀ y, precompIsom X L (eFun X y) = eFun X (L y)) ∧
    (∀ (B : (X → ℝ) → (X → ℝ)),
      (∀ f, EF X f → EF X (B f)) →
      (∀ f g, EF X f → EF X g → supDiffF X (B f) (B g) = supDiffF X f g) →
      (∀ y, B (eFun X y) = eFun X (L y)) →
      ∀ f, EF X f → B f = precompIsom X L f) ∧
    (∀ (M : X ≃ᵢ X) (f : X → ℝ), EF X f →
      precompIsom X (L.trans M) f = precompIsom X M (precompIsom X L f)) ∧
    (∀ f, DeltaF X f → DeltaF X (precompIsom X L f)) ∧
    (∀ f, DeltaF X f → ∃ g, DeltaF X g ∧ precompIsom X L g = f) ∧
    (∃ p : (X → ℝ) → (X → ℝ),
      (∀ f, DeltaF X f → EF X (p f)) ∧
      (∀ f, DeltaF X f → ∀ x, p f x ≤ f x) ∧
      (∀ f, EF X f → p f = f) ∧
      (∀ f g, DeltaF X f → DeltaF X g →
        supDiffF X (p f) (p g) ≤ supDiffF X f g) ∧
      (∀ f, DeltaF X f → p (precompIsom X L f) = precompIsom X L (p f))))

end Audit.A2824s11
