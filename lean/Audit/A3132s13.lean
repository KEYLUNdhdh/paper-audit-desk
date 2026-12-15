import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s13

noncomputable def cycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  σ.cycleType.card

noncomputable def omegaCoeff {n : ℕ} (N : ℕ) (σ : Equiv.Perm (Fin n)) : ℚ :=
  (N : ℚ) ^ ((cycleCount σ : ℤ) - (n : ℤ))

noncomputable def OmegaAlg {n : ℕ} (N : ℕ) : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  ∑ σ : Equiv.Perm (Fin n), omegaCoeff N σ • MonoidAlgebra.of ℚ (Equiv.Perm (Fin n)) σ

noncomputable def deltaOmega {n : ℕ} (N : ℕ) (g : Equiv.Perm (Fin n)) : ℚ :=
  ∑ ρ : Equiv.Perm (Fin n), if g * ρ = 1 then omegaCoeff N ρ else 0

noncomputable def corr2pt {n : ℕ} (Ns : Fin 3 → ℕ) (σ τ : Fin 3 → Equiv.Perm (Fin n)) : ℚ :=
  ∑ μ1 : Equiv.Perm (Fin n), ∑ μ2 : Equiv.Perm (Fin n),
    (∏ i : Fin 3, deltaOmega (Ns i) (μ1 * σ i * μ2 * (τ i)⁻¹)) *
      (((Ns 0 : ℚ) ^ n) * ((Ns 1 : ℚ) ^ n) * ((Ns 2 : ℚ) ^ n))

def claim_1 : Prop :=
  ∀ (n : ℕ) (Ns : Fin 3 → ℕ)
    (γ1 γ2 δ1 δ2 : Equiv.Perm (Fin n))
    (σ τ : Fin 3 → Equiv.Perm (Fin n)),
    (∀ (i : Fin 3) (π : Equiv.Perm (Fin n)),
      (MonoidAlgebra.of ℚ (Equiv.Perm (Fin n)) π) * (OmegaAlg (Ns i)) =
        (OmegaAlg (Ns i)) * (MonoidAlgebra.of ℚ (Equiv.Perm (Fin n)) π)) ∧
    corr2pt Ns (fun i => γ1 * σ i * γ2) (fun i => δ1 * τ i * δ2) =
      corr2pt Ns σ τ

end Audit.A3132s13
