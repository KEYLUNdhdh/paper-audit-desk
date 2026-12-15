import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s10

def Dset (X : Type) [MetricSpace X] : Set (X → ℝ) := {f | ∀ x y, dist x y ≤ f x + f y}
def Eset (X : Type) [MetricSpace X] : Set (X → ℝ) := {f | f ∈ Dset X ∧ ∀ g, g ∈ Dset X → (∀ x, g x ≤ f x) → g = f}
def Etype (X : Type) [MetricSpace X] : Type := {f // f ∈ Eset X}
noncomputable def claim_1 : Prop :=
  ∀ (X X' : Type) [MetricSpace X] [MetricSpace X'] (ι : X → X'),
    Function.Injective ι →
    (∀ x y, dist (ι x) (ι y) = dist x y) →
    (∃ h : Etype X → Etype X',
      (∀ f g, ∀ C : ℝ, (∀ x', |(h f).1 x' - (h g).1 x'| ≤ C) ↔ (∀ x, |f.1 x - g.1 x| ≤ C)) ∧
      (∀ f x, (h f).1 (ι x) = f.1 x)) ∧
    (∀ (g : Etype X) (f' : Etype X'), ∃ g' : Etype X',
      (∀ x, g'.1 (ι x) = g.1 x) ∧
      (∀ C : ℝ, (∀ x', |g'.1 x' - f'.1 x'| ≤ C) ↔ (∀ x, |g.1 x - f'.1 (ι x)| ≤ C)))

end Audit.A2824s10
