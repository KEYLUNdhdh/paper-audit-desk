import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s15

def isCoveredPlain {H : Type} [AddCommGroup H] (S : Finset H) (d : ℕ) : Prop :=
  ∃ Λ : Finset H, Λ.card ≤ d ∧ ∀ s ∈ S, ∃ e : H → ℤ,
    (∀ lam ∈ Λ, e lam = -1 ∨ e lam = 0 ∨ e lam = 1) ∧
    s = ∑ lam ∈ Λ, (e lam) • lam

noncomputable def spectrumEta {G H : Type} [Fintype G] [Fintype H] (ψ : H → G → ℂ)
    (A : Finset G) (η : ℝ) : Finset H :=
  Finset.univ.filter (fun γ => η * (A.card : ℝ) ≤ ‖∑ x ∈ A, ψ γ x‖)

noncomputable def claim_1 : Prop :=
  ∃ c1 : ℝ, 0 < c1 ∧ ∃ c2 : ℝ, 0 < c2 ∧
  ∀ (G H : Type) [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    (ψ : H → G → ℂ) (A : Finset G) (η : ℝ), 0 ≤ η → η ≤ 1 →
  ∃ Δ' : Finset H, Δ' ⊆ spectrumEta ψ A η ∧
  ∃ d : ℕ, isCoveredPlain Δ' d ∧
    c1 * η * ((spectrumEta ψ A η).card : ℝ) ≤ (Δ'.card : ℝ) ∧
    (d : ℝ) ≤ c2 * η⁻¹ * Real.log (1 / ((A.card : ℝ) / (Fintype.card G : ℝ)))

end Audit.A3491s15
