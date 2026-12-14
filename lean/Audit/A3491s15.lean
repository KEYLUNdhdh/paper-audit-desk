import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s15

noncomputable def Norm1Fun {G : Type*} [Fintype G] (f : G → ℂ) : ℝ :=
  ∑ x : G, ‖f x‖
noncomputable def FourierFun {G H : Type*} [Fintype G] [Fintype H] (ev : H → G → ℂ) (f : G → ℂ) (γ : H) : ℂ :=
  ∑ x : G, f x * ev γ x
noncomputable def SpectrumFun {G H : Type*} [Fintype G] [Fintype H] [DecidableEq H] (ev : H → G → ℂ) (f : G → ℂ) (η : ℝ) : Finset H :=
  Finset.univ.filter (fun γ => η * Norm1Fun f ≤ ‖FourierFun ev f γ‖)
noncomputable def CoveredR {H : Type*} [AddCommGroup H] (Γ S : Finset H) (d : ℝ) : Prop :=
  ∃ Λ : Finset H, (Λ.card : ℝ) ≤ d ∧ ∀ s ∈ S, ∃ g1 ∈ Γ, ∃ g2 ∈ Γ, ∃ e : H → ℤ,
    (∀ x : H, x ∈ Λ → e x = -1 ∨ e x = 0 ∨ e x = 1) ∧ s = g1 - g2 + ∑ x ∈ Λ, e x • x
noncomputable def claim_1 : Prop :=
  ∀ {G H : Type*} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] [AddCommGroup G] [AddCommGroup H]
    (ev : H → G → ℂ) (A : Finset G) (α η : ℝ),
    α = ((A.card : ℝ)) / ((Nat.card G : ℝ)) → 0 ≤ η → η ≤ 1 →
    ∃ C1 : ℝ, 0 < C1 ∧ ∃ C2 : ℝ, 0 < C2 ∧ ∃ Δp : Finset H,
      Δp ⊆ SpectrumFun ev (fun x => if x ∈ A then (1 : ℂ) else 0) η ∧
      ((Δp.card : ℝ)) ≥ C1 * η * ((SpectrumFun ev (fun x => if x ∈ A then (1 : ℂ) else 0) η).card : ℝ) ∧
      ∃ d : ℝ, d ≤ C2 * η⁻¹ * Real.log (α⁻¹) ∧
        CoveredR (SpectrumFun ev (fun x => if x ∈ A then (1 : ℂ) else 0) η) Δp d

end Audit.A3491s15
