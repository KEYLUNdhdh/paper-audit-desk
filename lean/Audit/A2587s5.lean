import Mathlib

set_option autoImplicit false

namespace Audit.A2587s5

def tNormProp (T : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → T x y ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → T x y = T y x) ∧
  (∀ x y z : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → z ∈ Set.Icc (0 : ℝ) 1 → T x (T y z) = T (T x y) z) ∧
  (∀ x y z : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → z ∈ Set.Icc (0 : ℝ) 1 → y ≤ z → T x y ≤ T x z) ∧
  (∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → T x 1 = x)

def genPseudoHomogProp (T F : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → F x y ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x y lam : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → lam ∈ Set.Icc (0 : ℝ) 1 → T (lam * x) (lam * y) = F lam (T x y))

def diagT (T : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := T x x

def leftContDiagProp (T : ℝ → ℝ → ℝ) : Prop :=
  ∀ x0 : ℝ, x0 ∈ Set.Ioo (0 : ℝ) 1 → ContinuousWithinAt (diagT T) (Set.Ioo (0 : ℝ) 1 ∩ Set.Iio x0) x0

def claim_1 : Prop :=
  ∀ T : ℝ → ℝ → ℝ, tNormProp T → (∃ F : ℝ → ℝ → ℝ, genPseudoHomogProp T F) → (leftContDiagProp T ↔ ContinuousOn (diagT T) (Set.Ioo (0 : ℝ) 1))

end Audit.A2587s5
