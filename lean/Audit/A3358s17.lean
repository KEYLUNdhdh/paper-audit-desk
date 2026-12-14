import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s17

open Filter Topology MeasureTheory Matrix
def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → (Fin n → ℝ)),
    LinearIndependent ℝ X →
    ∀ (Aseq : ℕ → (Fin n → ℝ) → Finset (Fin m))
      (muSeq : ℕ → (Fin n → ℝ) → (Fin n → ℝ)),
      ∃ G : ℕ → Set (Fin n → ℝ),
        (∀ k, G (k + 1) ⊆ G k) ∧
        ∀ k, k ≤ m →
          IsOpen (G k) ∧
          volume (G k)ᶜ = 0 ∧
          ∀ y ∈ G k,
            (∃ U ∈ 𝓝 y, ∀ y' ∈ U, Aseq k y' = Aseq k y ∧ Aseq (k + 1) y' = Aseq (k + 1) y) ∧
            (Aseq (k + 1) y).card = (Aseq k y).card + 1 ∧
            ∃ U ∈ 𝓝 y, ∃ L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), ∀ y' ∈ U, muSeq k y' = L y'

end Audit.A3358s17
