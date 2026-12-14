import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s14

noncomputable def Lfun (δ : ℝ) : ℝ :=
  2 + (⌈Real.log (δ⁻¹)⌉ : ℝ)

noncomputable def fourier {G : Type} [AddCommGroup G] [Fintype G] (B : Finset G) (f : B → ℂ) (γ : AddChar G ℂ) : ℂ :=
  ∑ x : B, f x * γ x.1

noncomputable def normOne {G : Type} [AddCommGroup G] [Fintype G] (B : Finset G) (f : B → ℂ) : ℝ :=
  ∑ x : B, ‖f x‖

noncomputable def normInf {G : Type} [AddCommGroup G] [Fintype G] (B : Finset G) (f : B → ℂ) : ℝ :=
  ⨆ x : B, ‖f x‖

noncomputable def spectrum {G : Type} [AddCommGroup G] [Fintype G] [Fintype (AddChar G ℂ)] (B : Finset G) (f : B → ℂ) (η : ℝ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter fun γ => η * normOne B f ≤ ‖fourier B f γ‖

noncomputable def spectrumOfSet {G : Type} [AddCommGroup G] [Fintype G] [Fintype (AddChar G ℂ)] (B : Finset G) (ε : ℝ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter fun γ => ε * (B.card : ℝ) ≤ ‖∑ x ∈ B, γ x‖

noncomputable def coveredBy {G : Type} [AddCommGroup G] [Fintype G] (Γ S : Finset (AddChar G ℂ)) (d : ℝ) : Prop :=
  ∃ Λ : Finset (AddChar G ℂ), (Λ.card : ℝ) ≤ d ∧
    ∀ s ∈ S, ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, ∃ e : AddChar G ℂ → ℤ,
      (∀ a ∈ Λ, e a = -1 ∨ e a = 0 ∨ e a = 1) ∧
      s = γ₁ - γ₂ + ∑ a ∈ Λ, (e a) • a

def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [Fintype (AddChar G ℂ)] (B : Finset G) (f : B → ℂ)
    (ω : AddChar G ℂ → ℝ) (η ε α : ℝ),
    B.Nonempty →
    (∀ γ, 0 ≤ ω γ) →
    (∀ γ, ω γ ≠ 0 → γ ∈ spectrum B f η) →
    0 < η →
    η ≤ 1 →
    α = normOne B f / (normInf B f * (B.card : ℝ)) →
    0 ≤ ε →
    ε ≤ Real.exp (-8 * Lfun η * Lfun α) →
    ∃ Δ' : Finset (AddChar G ℂ), Δ' ⊆ spectrum B f η ∧
      (2 : ℝ) ^ (-12 : ℤ) * η * (∑ γ, ω γ) ≤ ∑ γ ∈ Δ', ω γ ∧
      coveredBy (spectrumOfSet B ε) Δ' ((2 : ℝ) ^ 14 * Lfun α * η⁻¹)

end Audit.A3491s14
