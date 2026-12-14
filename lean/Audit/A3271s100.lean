import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s100

noncomputable def axisLine (n : ℕ) (g : (Fin n → ℝ) → ℝ) (i : Fin n) (y : Fin n → ℝ) :
    ℝ → ℝ := fun t => g (Function.update y i t)

def absContOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (N : ℕ) (a b : Fin N → ℝ),
      (∀ k, a k ≤ b k) →
      (∀ k, Set.Ioo (a k) (b k) ⊆ s) →
      (∀ k l, k ≠ l → Disjoint (Set.Ioo (a k) (b k)) (Set.Ioo (a l) (b l))) →
      (∑ k, (b k - a k)) < δ → (∑ k, |f (b k) - f (a k)|) < ε

noncomputable def partialAlong (n : ℕ) (g : (Fin n → ℝ) → ℝ) (i : Fin n)
    (y : Fin n → ℝ) : ℝ := deriv (axisLine n g i y) (y i)

def almostDifferentiable (n : ℕ) (g : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ i : Fin n, ∀ᵐ y ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)),
      ∀ a b : ℝ, a ≤ b → absContOn (axisLine n g i y) (Set.Icc a b)) ∧
  (∀ i : Fin n, ∀ᵐ y ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)),
      DifferentiableAt ℝ (axisLine n g i y) (y i)) ∧
  (∀ i : Fin n,
      MeasureTheory.LocallyIntegrable (partialAlong n g i) MeasureTheory.volume)

def weaklyDifferentiable (n : ℕ) (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ h : Fin n → (Fin n → ℝ) → ℝ,
    MeasureTheory.LocallyIntegrable g MeasureTheory.volume ∧
    (∀ i : Fin n, MeasureTheory.LocallyIntegrable (h i) MeasureTheory.volume) ∧
    ∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ⊤ φ → HasCompactSupport φ →
      (∫ y, g y * (fderiv ℝ φ y (Pi.single i (1 : ℝ))) ∂MeasureTheory.volume)
        = - ∫ y, h i y * φ y ∂MeasureTheory.volume

def claim_1 : Prop :=
  ∀ (n : ℕ) (g : (Fin n → ℝ) → ℝ),
    almostDifferentiable n g ↔ weaklyDifferentiable n g

end Audit.A3271s100
