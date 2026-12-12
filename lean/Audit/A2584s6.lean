import Mathlib

set_option autoImplicit false

namespace Audit.A2584s6

def IsTNorm (T : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, T x y ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, T x y = T y x) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    T x (T y z) = T (T x y) z) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    y ≤ z → T x y ≤ T x z) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, T x 1 = x)

def IsGeneralPseudoHomogeneous (T F : ℝ → ℝ → ℝ) : Prop :=
  IsTNorm T ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, F x y ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ l ∈ Set.Icc (0 : ℝ) 1,
    T (l * x) (l * y) = F l (T x y))

def deltaT (T : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := T x x

def claim_1 : Prop :=
  ∀ (T F : ℝ → ℝ → ℝ) (x0 : ℝ),
    IsGeneralPseudoHomogeneous T F →
    x0 ∈ Set.Ioo (0 : ℝ) 1 →
    Filter.Tendsto (fun x : ℝ => deltaT T x) (nhdsWithin x0 (Set.Ioc x0 1)) (nhds x0) →
    (∀ x ∈ Set.Ioo x0 1, deltaT T x = x) ∧
    (∀ x ∈ Set.Ioc x0 1, ∀ y ∈ Set.Ioc x0 1, T x y = min x y) ∧
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, T x y = min x y) ∨
      (T x0 x0 = x0 ∧ ∃ c : ℝ, 0 < c ∧ c < 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          ((0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
            ¬ (c ≤ x ∧ x < 1 ∧ c ≤ y ∧ y < 1)) → T x y = 0) ∧
          (¬ (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
            ¬ (c ≤ x ∧ x < 1 ∧ c ≤ y ∧ y < 1)) → T x y = min x y)))

end Audit.A2584s6
