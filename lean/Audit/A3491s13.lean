import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s13

noncomputable def E2mFun {H : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H] (ω : H → ℝ) (Γ : Finset H) (m : ℕ) : ℝ :=
  ∑ u : Fin m → H, ∑ v : Fin m → H,
    (∏ i : Fin m, ω (u i)) * (∏ i : Fin m, ω (v i)) *
      (if ((∑ i : Fin m, u i) - (∑ i : Fin m, v i)) ∈ Γ then (1 : ℝ) else 0)
noncomputable def L1Norm {H : Type*} [Fintype H] (ω : H → ℝ) : ℝ :=
  ∑ γ : H, ω γ
noncomputable def L2Norm {H : Type*} [Fintype H] (ω : H → ℝ) : ℝ :=
  Real.sqrt (∑ γ : H, (ω γ) ^ 2)
noncomputable def CoveredR {H : Type*} [AddCommGroup H] (Γ S : Finset H) (d : ℝ) : Prop :=
  ∃ Λ : Finset H, (Λ.card : ℝ) ≤ d ∧ ∀ s ∈ S, ∃ g1 ∈ Γ, ∃ g2 ∈ Γ, ∃ e : H → ℤ,
    (∀ x : H, x ∈ Λ → e x = -1 ∨ e x = 0 ∨ e x = 1) ∧ s = g1 - g2 + ∑ x ∈ Λ, e x • x
noncomputable def claim_1 : Prop :=
  ∀ {H : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H] (Γ : Finset H) (ω : H → ℝ) (m d n : ℕ),
    (∀ γ : H, 0 ≤ ω γ) → (∀ γ ∈ Γ, -γ ∈ Γ) → 2 ≤ m → n ≤ d → 2 ≤ n →
    (m : ℝ) ≤ (d : ℝ) / 4 → L2Norm ω ≤ Real.sqrt (m : ℝ) * ((d : ℝ))⁻¹ * L1Norm ω →
    (∃ Δ : Finset H, (∑ γ ∈ Δ, ω γ) ≥ ((n : ℝ) / (d : ℝ)) * L1Norm ω ∧ CoveredR Γ Δ (2 * (d : ℝ))) ∨
    E2mFun ω Γ m ≤ (2 : ℝ) ^ (13 * m + 6 * n) * (m : ℝ) ^ (2 * m) * (((d : ℝ)) ^ (2 * m))⁻¹ * (L1Norm ω) ^ (2 * m)

end Audit.A3491s13
