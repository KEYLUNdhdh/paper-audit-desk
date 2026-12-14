import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3588s26

def ExactFamily {ι : Type*} (X : ι → Type*) [∀ i, PseudoMetricSpace (X i)] : Prop :=
  ∀ R : ℝ, R > 0 → ∀ ε : ℝ, ε > 0 → ∃ B : ℝ, ∀ i,
    ∃ 𝒰 : Set (Set (X i)), ∃ ψ : Set (X i) → X i → ℝ,
      (∀ U ∈ 𝒰, ∀ x, x ∉ U → ψ U x = 0) ∧
      (∀ U x, ψ U x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, ∑' U : 𝒰, ψ U.1 x = 1) ∧
      ⋃₀ 𝒰 = Set.univ ∧
      (∀ U ∈ 𝒰, Metric.diam U ≤ B) ∧
      ∀ x y : X i, dist x y ≤ R →
        ∑' U : 𝒰, |ψ U.1 x - ψ U.1 y| ≤ ε
def EquiExactFamily {ι : Type*} (X : ι → Type*) [∀ i, PseudoMetricSpace (X i)] : Prop :=
  ∀ R : ℝ, R > 0 → ∀ ε : ℝ, ε > 0 → ∃ B : ℝ, ∀ i,
    ∃ 𝒰 : Set (Set (X i)), ∃ ψ : 𝒰 → X i → ℝ,
      (∀ U : 𝒰, ∀ x, x ∉ U.1 → ψ U x = 0) ∧
      (∀ U x, ψ U x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, ∑' U : 𝒰, ψ U x = 1) ∧
      ⋃₀ 𝒰 = Set.univ ∧
      (∀ U ∈ 𝒰, Metric.diam U ≤ B) ∧
      ∀ x y : X i, dist x y ≤ R →
        ∑' U : 𝒰, |ψ U x - ψ U y| ≤ ε
def claim_1 : Prop :=
  ∀ {ι : Type*} (X : ι → Type*) [∀ i, PseudoMetricSpace (X i)],
    ExactFamily X ↔ EquiExactFamily X

end Audit.A3588s26
