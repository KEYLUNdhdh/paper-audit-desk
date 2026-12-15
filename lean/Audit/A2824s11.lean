import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s11

def DeltaSet (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∀ x y : X, dist x y ≤ f x + f y}

def HullSet (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | f ∈ DeltaSet X ∧ ∀ g : X → ℝ, g ∈ DeltaSet X → (∀ x : X, g x ≤ f x) → g = f}

def Hull (X : Type*) [MetricSpace X] : Type _ :=
  {f : X → ℝ // f ∈ HullSet X}

def embFun (X : Type*) [MetricSpace X] (y : X) : X → ℝ :=
  fun x => dist x y

def claim_1 : Prop :=
  ∀ (X : Type*) [MetricSpace X] [Nonempty X],
    (∀ L : X ≃ᵢ X,
      (∃! Lb : Hull X → Hull X,
        (∀ f : Hull X, ∀ x : X, (Lb f).1 x = f.1 (L.symm x)) ∧
        (∀ f g : Hull X,
          (⨆ x : X, |(Lb f).1 x - (Lb g).1 x|) =
            ⨆ x : X, |f.1 x - g.1 x|) ∧
        (∀ x : X, ∀ hx : embFun X x ∈ HullSet X,
          ∀ hx' : embFun X (L x) ∈ HullSet X,
            Lb ⟨embFun X x, hx⟩ = ⟨embFun X (L x), hx'⟩)) ∧
      (∀ choice : (X ≃ᵢ X) → Hull X → Hull X,
        (∀ (L : X ≃ᵢ X) (f : Hull X) (x : X),
          (choice L f).1 x = f.1 (L.symm x)) →
        (∀ f : Hull X, choice 1 f = f) ∧
          ∀ (L M : X ≃ᵢ X) (f : Hull X),
            choice L (choice M f) = choice (L * M) f)) ∧
    (∀ L : X ≃ᵢ X,
      (∃ Φ : (X → ℝ) →ₗ[ℝ] (X → ℝ),
        (∀ (f : X → ℝ) (x : X), Φ f x = f (L.symm x)) ∧
        Function.Surjective Φ ∧
        ∀ f : X → ℝ, Φ f ∈ DeltaSet X ↔ f ∈ DeltaSet X) ∧
      ∃ p : (X → ℝ) → (X → ℝ),
        (∀ f : X → ℝ, f ∈ DeltaSet X → p f ∈ HullSet X) ∧
        (∀ f : X → ℝ, f ∈ DeltaSet X → ∀ x : X, p f x ≤ f x) ∧
        (∀ f : X → ℝ, f ∈ HullSet X → p f = f) ∧
        (∀ f g : X → ℝ, f ∈ DeltaSet X → g ∈ DeltaSet X →
          (⨆ x : X, |p f x - p g x|) ≤ ⨆ x : X, |f x - g x|) ∧
        ∀ f : X → ℝ, f ∈ DeltaSet X → ∀ x : X,
          p (fun u => f (L.symm u)) x = p f (L.symm x))

end Audit.A2824s11
