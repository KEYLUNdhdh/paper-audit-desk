import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s86

def IsNormOnField {K : Type} [Field K] (γ : K → ℝ) : Prop :=
  (∀ x : K, 0 ≤ γ x) ∧
  (∀ x : K, γ x = 0 ↔ x = 0) ∧
  (∀ x y : K, γ (x * y) = γ x * γ y) ∧
  (∀ x y : K, γ (x + y) ≤ γ x + γ y)

def IsDiscreteNormOnField {K : Type} [Field K] (γ : K → ℝ) : Prop :=
  IsNormOnField γ ∧
  ∃ q : ℝ, 1 < q ∧ ∀ x : K, x ≠ 0 → ∃ k : ℤ, γ x = q ^ k

def IsUniformizer {K : Type} [Field K] (γ : K → ℝ) (π : K) : Prop :=
  π ≠ 0 ∧ γ π < 1 ∧ ∀ x : K, γ x < 1 → ∃ y : K, γ y ≤ 1 ∧ x = π * y

noncomputable def lengthGamma {n : ℕ} {K : Type} [Field K] (γ : K → ℝ)
    (g : Matrix.GeneralLinearGroup (Fin n) K) : ℝ :=
  Real.log (⨆ i : Fin n, ⨆ j : Fin n,
    max (γ (g.1 i j)) (γ ((g⁻¹).1 i j)))

def claim_1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (γ : K → ℝ),
    IsDiscreteNormOnField γ →
    ∀ π : K, IsUniformizer γ π →
      ∃ D U T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K),
        (∀ g : Matrix.GeneralLinearGroup (Fin n) K,
          g ∈ D ↔ ∃ k : Fin n → ℤ,
            (∀ i j : Fin n, i ≠ j → g.1 i j = 0) ∧
            ∀ i : Fin n, g.1 i i = π ^ k i) ∧
        (∀ g : Matrix.GeneralLinearGroup (Fin n) K,
          g ∈ U ↔
            (∀ i j : Fin n, j < i → g.1 i j = 0) ∧
            ∀ i : Fin n, g.1 i i = 1) ∧
        (∀ d ∈ D, ∀ u ∈ U, d * u * d⁻¹ ∈ U) ∧
        (∀ g : Matrix.GeneralLinearGroup (Fin n) K,
          g ∈ T ↔ ∃ d ∈ D, ∃ u ∈ U, g = d * u) ∧
        (∀ g : Matrix.GeneralLinearGroup (Fin n) K,
          g ∈ T ↔ ∀ i j : Fin n, j < i → g.1 i j = 0) ∧
        (∃ ℓD : D → ℝ, (∀ x : D, ℓD x = lengthGamma γ x.1) ∧
          ∀ x y : D, ℓD (x⁻¹ * y) = lengthGamma γ (x.1⁻¹ * y.1)) ∧
        (∃ ℓU : U → ℝ, (∀ x : U, ℓU x = lengthGamma γ x.1) ∧
          ∀ x y : U, ℓU (x⁻¹ * y) = lengthGamma γ (x.1⁻¹ * y.1)) ∧
        (∃ ℓT : T → ℝ, (∀ x : T, ℓT x = lengthGamma γ x.1) ∧
          ∀ x y : T, ℓT (x⁻¹ * y) = lengthGamma γ (x.1⁻¹ * y.1))

end Audit.A3637s86
