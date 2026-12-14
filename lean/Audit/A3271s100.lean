import Mathlib

set_option autoImplicit false

namespace Audit.A3271s100

noncomputable def pd {n : ℕ} (g : (Fin n → ℝ) → ℝ) (i : Fin n) (y : Fin n → ℝ) : ℝ :=
  deriv (fun t => g (Function.update y i t)) (y i)
def LineAbsCont {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ i : Fin n, ∀ᵐ base ∂MeasureTheory.volume, ∀ a b : ℝ, a ≤ b → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ι : Type) [Fintype ι] (l r : ι → ℝ),
      (∀ k, a ≤ l k ∧ l k ≤ r k ∧ r k ≤ b) → (∀ k, r k - l k < δ) →
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (Set.Ioo (l k₁) (r k₁)) (Set.Ioo (l k₂) (r k₂))) →
      ∑ k, |(fun t => g (Function.update base i t)) (r k) -
        (fun t => g (Function.update base i t)) (l k)| < ε
noncomputable def AlmostDiff {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Prop :=
  LineAbsCont g ∧ ∀ i : Fin n, MeasureTheory.LocallyIntegrable (fun y => pd g i y) MeasureTheory.volume
def claim_1 : Prop :=
  ∀ (n : ℕ) (g : (Fin n → ℝ) → ℝ),
    AlmostDiff g ↔
      (LineAbsCont g ∧ ∀ i : Fin n, MeasureTheory.LocallyIntegrable (fun y => pd g i y) MeasureTheory.volume)

end Audit.A3271s100
