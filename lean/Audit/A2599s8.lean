import Mathlib

set_option autoImplicit false

namespace Audit.A2599s8

noncomputable def innerAH {α : Type*} (A : (α → ℝ) → ℝ) (h f g : α → ℝ) : ℝ :=
  A (fun t => f t * g t * h t) / A h
def claim_1 : Prop :=
  ∀ (α : Type*) (L : Set (α → ℝ)) (A : (α → ℝ) → ℝ) (h f g : α → ℝ) (m M : ℝ),
    (∀ u, u ∈ L → ∀ v, v ∈ L → u + v ∈ L) →
    (∀ (c : ℝ), ∀ u, u ∈ L → c • u ∈ L) →
    (∀ (a b : ℝ), ∀ u, u ∈ L → ∀ v, v ∈ L → A (a • u + b • v) = a * A u + b * A v) →
    (∀ u, u ∈ L → ∀ v, v ∈ L → (∀ t, v t ≤ u t) → A v ≤ A u) →
    (∀ t, 0 ≤ h t) →
    (∀ u, u ∈ L → ∀ v, v ∈ L → (fun t => u t * v t * h t) ∈ L ∧ (fun t => u t * h t) ∈ L ∧ (fun t => v t * h t) ∈ L) →
    (fun t => f t * g t * h t) ∈ L →
    (fun t => (f t) ^ 2 * h t) ∈ L →
    (fun t => (g t) ^ 2 * h t) ∈ L →
    0 < A h →
    0 ≤ innerAH A h (fun t => M * g t - f t) (fun t => f t - m * g t) →
    0 ≤ A (fun t => h t * (f t) ^ 2) * A (fun t => h t * (g t) ^ 2) - (A (fun t => h t * f t * g t)) ^ 2 ∧
    A (fun t => h t * (f t) ^ 2) * A (fun t => h t * (g t) ^ 2) - (A (fun t => h t * f t * g t)) ^ 2 ≤ (1 / 4) * (M - m) ^ 2 * (A (fun t => h t * (g t) ^ 2)) ^ 2

end Audit.A2599s8
