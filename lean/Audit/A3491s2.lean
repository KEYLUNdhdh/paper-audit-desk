import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s2

open Classical

noncomputable def energy2m {G : Type} [AddCommGroup G] [Fintype G] (m : ℕ)
    (ω : AddChar G ℂ → ℝ) (Γ : Set (AddChar G ℂ)) : ℝ :=
  ∑ u : Fin m → AddChar G ℂ, ∑ v : Fin m → AddChar G ℂ,
    (∏ i, ω (u i)) * (∏ j, ω (v j)) *
      (if (∏ i, u i) * (∏ j, v j)⁻¹ ∈ Γ then 1 else 0)

noncomputable def spectrumFinset {G : Type} [AddCommGroup G] [Fintype G] (B : Finset G) (ε : ℝ) :
    Set (AddChar G ℂ) :=
  {γ | ε * (B.card : ℝ) ≤ ‖∑ x ∈ B, γ x‖}

noncomputable def norm1C {ι : Type} [Fintype ι] (f : ι → ℂ) : ℝ :=
  ∑ x, ‖f x‖

noncomputable def normpC {ι : Type} [Fintype ι] (f : ι → ℂ) (p : ℝ) : ℝ :=
  Real.rpow (∑ x, Real.rpow ‖f x‖ p) p⁻¹

noncomputable def norm1R {α : Type} [Fintype α] (ω : α → ℝ) : ℝ :=
  ∑ x, ‖ω x‖

noncomputable def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
    ∀ (B : Finset G) (η : ℝ), 0 ≤ η → η ≤ 1 →
      ∀ (f : B → ℂ) (ω : AddChar G ℂ → ℝ),
        (∀ γ, γ ∉ (Set.univ : Set (AddChar G ℂ)) → ω γ = 0) →
        (∀ γ, 0 ≤ ω γ) →
        ∀ m : ℕ, 1 ≤ m →
          norm1R ω ^ (2 * m) *
            ((η * norm1C f /
              (normpC f ((2 * (m : ℝ)) / (2 * (m : ℝ) - 1)) *
                Real.rpow (B.card : ℝ) ((2 * (m : ℝ))⁻¹))) ^ (2 * m) - ε) ≤
            energy2m m ω (spectrumFinset B ε)

end Audit.A3491s2
