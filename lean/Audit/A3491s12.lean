import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s12

noncomputable def normTwo {H : Type} [Fintype H] (ω : H → ℝ) : ℝ :=
  Real.sqrt (∑ x : H, ω x ^ 2)

def energyTwo {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (ω : H → ℝ) (Γ : Finset H) (m : ℕ) : ℝ :=
  ∑ γ : Fin m → H, ∑ γ' : Fin m → H,
    (∏ i : Fin m, ω (γ i)) * (∏ i : Fin m, ω (γ' i)) *
      (if (∑ i : Fin m, γ i) - (∑ i : Fin m, γ' i) ∈ Γ then (1 : ℝ) else 0)

def energySharp {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (ω : H → ℝ) (Γ : Finset H) (t₁ t₂ : ℕ) : ℝ :=
  ∑ Δ₁ ∈ Finset.univ.filter (fun Δ : Finset H => Δ.card = t₁),
    ∑ Δ₂ ∈ Finset.univ.filter (fun Δ : Finset H => Δ.card = t₂),
      if Disjoint Δ₁ Δ₂ then
        (∏ γ ∈ Δ₁ ∪ Δ₂, ω γ) *
          (if (∑ γ ∈ Δ₁, γ) - (∑ γ ∈ Δ₂, γ) ∈ Γ then (1 : ℝ) else 0)
      else 0

def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
    ∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H],
      ∀ (Γ : Finset H) (ω : H → ℝ), (∀ x : H, 0 ≤ ω x) →
        ∀ m : ℕ, 2 ≤ m →
          energyTwo ω Γ m ≤
            (2 : ℝ) ^ (4 * m) * (Nat.factorial m : ℝ) ^ 2 * normTwo ω ^ (2 * m) *
              ∑ t₁ ∈ Finset.range (m + 1), ∑ t₂ ∈ Finset.range (m + 1),
                normTwo ω ^ (-((t₁ + t₂ : ℕ) : ℤ)) /
                  Real.sqrt ((Nat.factorial (m - t₁) * Nat.factorial (m - t₂) : ℕ) : ℝ) *
                  ⨆ lam : H, energySharp ω (Γ.image (fun γ => γ + lam)) t₁ t₂

end Audit.A3491s12
