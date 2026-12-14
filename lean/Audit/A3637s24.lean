import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s24

def BoundedD {α : Type} (d : α → α → ℝ) (S : Set α) : Prop :=
  ∃ M : ℝ, ∀ x ∈ S, ∀ y ∈ S, d x y ≤ M

def FADMetric (α : Type) (d : α → α → ℝ) : Prop :=
  ∃ n : ℕ, ∀ r : ℝ, 0 < r →
    ∃ S : Fin (n + 1) → Set α,
    ∃ T : Fin (n + 1) → ℕ → Set α,
      (∀ x : α, ∃ i : Fin (n + 1), x ∈ S i) ∧
      (∀ i : Fin (n + 1), ∀ x ∈ S i, ∃ j : ℕ, x ∈ T i j) ∧
      (∀ i : Fin (n + 1), ∀ j : ℕ, ∀ x ∈ T i j, x ∈ S i) ∧
      (∀ i : Fin (n + 1), ∀ j k : ℕ, j ≠ k →
        ∀ x ∈ T i j, ∀ y ∈ T i k, r ≤ d x y) ∧
      ∃ M : ℝ, ∀ i : Fin (n + 1), ∀ j : ℕ,
        ∀ x ∈ T i j, ∀ y ∈ T i j, d x y ≤ M

def DepthSet : ℕ → (α : Type) → (α → α → ℝ) → Set α → Prop
  | 0, α, d, S => BoundedD d S
  | n + 1, α, d, S =>
      ∀ r : ℝ, 0 < r →
        ∃ A : Set α, ∃ B : Set α,
        ∃ U : ℕ → Set α, ∃ V : ℕ → Set α,
          (∀ x ∈ A, x ∈ S) ∧
          (∀ x ∈ B, x ∈ S) ∧
          (∀ x ∈ S, x ∈ A ∨ x ∈ B) ∧
          (∀ x ∈ A, ∃ j : ℕ, x ∈ U j) ∧
          (∀ x ∈ B, ∃ j : ℕ, x ∈ V j) ∧
          (∀ j : ℕ, ∀ x ∈ U j, x ∈ A) ∧
          (∀ j : ℕ, ∀ x ∈ V j, x ∈ B) ∧
          (∀ j k : ℕ, j ≠ k → ∀ x ∈ U j, ∀ y ∈ U k, r ≤ d x y) ∧
          (∀ j k : ℕ, j ≠ k → ∀ x ∈ V j, ∀ y ∈ V k, r ≤ d x y) ∧
          (∀ j : ℕ, DepthSet n α d (U j)) ∧
          (∀ j : ℕ, DepthSet n α d (V j))

def InCfin (α : Type) (d : α → α → ℝ) : Prop :=
  ∃ n : ℕ, DepthSet n α d Set.univ

def HasFDC (α : Type) (d : α → α → ℝ) : Prop :=
  ∃ n : ℕ, DepthSet n α d Set.univ

def IsMetricD (α : Type) (d : α → α → ℝ) : Prop :=
  (∀ x y : α, 0 ≤ d x y) ∧
  (∀ x : α, d x x = 0) ∧
  (∀ x y : α, d x y = 0 → x = y) ∧
  (∀ x y : α, d x y = d y x) ∧
  (∀ x y z : α, d x z ≤ d x y + d y z)

def claim_1 : Prop :=
  ∀ (X : Type) (d : X → X → ℝ), IsMetricD X d →
    (FADMetric X d ↔ InCfin X d) ∧
    (FADMetric X d → HasFDC X d)

end Audit.A3637s24
