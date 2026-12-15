import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s13

def span3 {Gh : Type} [AddCommGroup Gh] (Λ : Finset Gh) : Set Gh :=
  {y | ∃ ε : Gh → ℤ, (∀ x, ε x = -1 ∨ ε x = 0 ∨ ε x = 1) ∧
    (∀ x, x ∉ Λ → ε x = 0) ∧ y = ∑ x ∈ Λ, ε x • x}

def coveredBy {Gh : Type} [AddCommGroup Gh] (S : Set Gh) (Γ : Set Gh) (d : ℕ) : Prop :=
  ∃ Λ : Finset Gh, Λ.card ≤ d ∧ ∀ s ∈ S, ∃ g ∈ Γ, ∃ g' ∈ Γ, ∃ y ∈ span3 Λ, s = g - g' + y

noncomputable def energyFun {Gh : Type} [AddCommGroup Gh] [Fintype Gh] (ω : Gh → ℝ) (Γ : Set Gh) (m : ℕ) : ℝ :=
  ∑ γ : Fin m → Gh, ∑ γ' : Fin m → Gh,
    (∏ i, ω (γ i)) * (∏ i, ω (γ' i)) *
      Set.indicator Γ (fun _ => (1 : ℝ)) ((∑ i, γ i) - (∑ i, γ' i))

def normOneFun {Gh : Type} [Fintype Gh] (ω : Gh → ℝ) : ℝ :=
  ∑ γ, ω γ

noncomputable def normTwoFun {Gh : Type} [Fintype Gh] (ω : Gh → ℝ) : ℝ :=
  Real.sqrt (∑ γ, (ω γ) ^ 2)

def claim_1 : Prop :=
  ∀ (Gh : Type) [AddCommGroup Gh] [Fintype Gh] (Γ : Set Gh),
    (∀ γ ∈ Γ, -γ ∈ Γ) →
    ∀ (ω : Gh → ℝ), (∀ γ, 0 ≤ ω γ) →
    ∀ (m d n : ℕ), 2 ≤ m → 2 ≤ n → n ≤ d →
      (m : ℝ) ≤ (d : ℝ) / 4 →
      normTwoFun ω ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ)⁻¹ * normOneFun ω →
      (∃ Δ : Finset Gh, ((n : ℝ) / (d : ℝ)) * normOneFun ω ≤ ∑ γ ∈ Δ, ω γ ∧
        coveredBy (↑Δ) Γ (2 * d)) ∨
      energyFun ω Γ m ≤
        (2 : ℝ) ^ (13 * m + 6 * n) * (m : ℝ) ^ (2 * m) * (d : ℝ) ^ (-((2 * m : ℕ) : ℤ)) *
          (normOneFun ω) ^ (2 * m)

end Audit.A3491s13
