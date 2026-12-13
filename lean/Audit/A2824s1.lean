import Mathlib

set_option autoImplicit false

namespace Audit.A2824s1

noncomputable def InjMet (X : Type) [MetricSpace X] : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A → X),
    (∀ a a' : A, dist (f a) (f a') ≤ dist (a : B) (a' : B)) →
    ∃ g : B → X, (∀ a : A, g (a : B) = f a) ∧
      ∀ b b' : B, dist (g b) (g b') ≤ dist b b'

noncomputable def FixSetOf (X : Type) [MetricSpace X] (Λ : Subgroup (X ≃ᵢ X)) : Set X :=
  {x | ∀ L ∈ Λ, L x = x}

noncomputable def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X], InjMet X →
    ∀ (Λ : Subgroup (X ≃ᵢ X)),
      (∀ x : X, ∃ r : ℝ, ∀ L ∈ Λ, dist (L x) x ≤ r) →
      Nonempty (FixSetOf X Λ) ∧ InjMet (FixSetOf X Λ) ∧
      ContractibleSpace (FixSetOf X Λ)

end Audit.A2824s1
