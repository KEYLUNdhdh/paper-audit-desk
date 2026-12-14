import Mathlib

set_option autoImplicit false

namespace Audit.A3336s86

def IsNormOnField {K : Type*} [Field K] (γ : K → ℝ) : Prop :=
  (∀ x : K, 0 ≤ γ x) ∧
  (∀ x : K, γ x = 0 ↔ x = 0) ∧
  (∀ x y : K, γ (x * y) = γ x * γ y) ∧
  (∀ x y : K, γ (x + y) ≤ γ x + γ y)

def IsDiscreteNormOnField {K : Type*} [Field K] (γ : K → ℝ) : Prop :=
  IsNormOnField γ ∧
  ∃ c : ℝ, 1 < c ∧
    ∀ x : K, x ≠ 0 → ∃ k : ℤ, γ x = c ^ k

def IsUniformizer {K : Type*} [Field K] (γ : K → ℝ) (π : K) : Prop :=
  π ≠ 0 ∧ γ π < 1 ∧
  ∀ x : K, γ x < 1 ↔ ∃ y : K, x = π * y

def DiagPow {K : Type*} [Field K] {n : ℕ} (π : K)
    (g : Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  ∃ e : Fin n → ℤ,
    (∀ i : Fin n, g.1 i i = π ^ e i) ∧
    ∀ i j : Fin n, i ≠ j → g.1 i j = 0

def UnipUpper {K : Type*} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  (∀ i j : Fin n, j < i → g.1 i j = 0) ∧
  ∀ i : Fin n, g.1 i i = 1

def UpperTri {K : Type*} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  ∀ i j : Fin n, j < i → g.1 i j = 0

def IsLengthGamma {K : Type*} [Field K] {n : ℕ} (γ : K → ℝ)
    (l : Matrix.GeneralLinearGroup (Fin n) K → ℝ) : Prop :=
  ∀ g : Matrix.GeneralLinearGroup (Fin n) K,
    l g = Real.log (⨆ i : Fin n, ⨆ j : Fin n,
      max (γ (g.1 i j)) (γ ((g⁻¹).1 i j)))

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ) (γ : K → ℝ) (π : K),
    IsDiscreteNormOnField γ →
    IsUniformizer γ π →
    ∃ D U T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K),
      (∀ g : Matrix.GeneralLinearGroup (Fin n) K, g ∈ D ↔ DiagPow π g) ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin n) K, g ∈ U ↔ UnipUpper g) ∧
      (∀ d : Matrix.GeneralLinearGroup (Fin n) K, d ∈ D →
        ∀ u : Matrix.GeneralLinearGroup (Fin n) K, u ∈ U →
          d * u * d⁻¹ ∈ U) ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin n) K,
        g ∈ T ↔ ∃ d : Matrix.GeneralLinearGroup (Fin n) K, d ∈ D ∧
          ∃ u : Matrix.GeneralLinearGroup (Fin n) K, u ∈ U ∧ g = d * u) ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin n) K, g ∈ T ↔ UpperTri g) ∧
      ∃ l : Matrix.GeneralLinearGroup (Fin n) K → ℝ,
        IsLengthGamma γ l ∧
        (∀ a b : D, l (a.1⁻¹ * b.1) = l (a.1⁻¹ * b.1)) ∧
        (∀ a b : U, l (a.1⁻¹ * b.1) = l (a.1⁻¹ * b.1)) ∧
        (∀ a b : T, l (a.1⁻¹ * b.1) = l (a.1⁻¹ * b.1))

end Audit.A3336s86
