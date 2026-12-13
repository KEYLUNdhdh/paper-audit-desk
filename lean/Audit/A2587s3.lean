import Mathlib

set_option autoImplicit false

namespace Audit.A2587s3

def IsTNorm (T : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, ∀ y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y ∈ Set.Icc 0 1) ∧
  (∀ x : ℝ, ∀ y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y = T y x) ∧
  (∀ x : ℝ, ∀ y : ℝ, ∀ z : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
    T x (T y z) = T (T x y) z) ∧
  (∀ x : ℝ, ∀ y : ℝ, ∀ z : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
    y ≤ z → T x y ≤ T x z) ∧
  (∀ x : ℝ, x ∈ Set.Icc 0 1 → T x 1 = x)

def TM : ℝ → ℝ → ℝ := fun x y => min x y

def GenPseudo (T : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  IsTNorm T ∧
  (∀ x : ℝ, ∀ y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y ∈ Set.Icc 0 1) ∧
  (∀ x : ℝ, ∀ y : ℝ, ∀ w : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → w ∈ Set.Icc 0 1 →
    T (w * x) (w * y) = F w (T x y))

def claim_1 : Prop :=
  ∀ T : ℝ → ℝ → ℝ, ∀ F : ℝ → ℝ → ℝ, GenPseudo T F →
    ((∀ x : ℝ, ∀ y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y = TM x y) ↔
     (∀ x : ℝ, ∀ y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = x * y)) ∧
    ((∀ x : ℝ, ∀ y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = x * y) ↔
     (∀ x : ℝ, ∀ y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = F y x)) ∧
    ((∀ x : ℝ, ∀ y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = F y x) ↔
     (∀ x : ℝ, x ∈ Set.Icc 0 1 → F x 1 = x))

end Audit.A2587s3
