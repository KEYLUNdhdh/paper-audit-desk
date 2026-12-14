import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s18

noncomputable def Lsh (δ : ℝ) : ℝ :=
  2 + (⌈Real.log δ⁻¹⌉ : ℝ)

noncomputable def bohrSet (N : ℕ) [NeZero N] (Γ : Finset (ZMod N → ℂ)) (ρ : (ZMod N → ℂ) → ℝ) : Finset (ZMod N) :=
  Finset.univ.filter fun n => ∀ γ ∈ Γ, ‖γ n - 1‖ < ρ γ

def IsRegularBohr (N : ℕ) [NeZero N] (Γ : Finset (ZMod N → ℂ)) (ρ : (ZMod N → ℂ) → ℝ) : Prop :=
  ∀ κ : ℝ, |κ| ≤ (2 : ℝ) ^ (-6 : ℤ) * (Γ.card : ℝ)⁻¹ →
    |((bohrSet N Γ (fun γ => (1 + κ) * ρ γ)).card : ℝ) - ((bohrSet N Γ ρ).card : ℝ)| ≤
      (2 : ℝ) ^ (6 : ℤ) * (Γ.card : ℝ) * |κ| * ((bohrSet N Γ ρ).card : ℝ)

def indS {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (x : ZMod N) : ℝ :=
  if x ∈ S then 1 else 0

def innerCount {N : ℕ} [NeZero N] (A₁ A₂ A₃ : Finset (ZMod N)) : ℝ :=
  ∑ x : ZMod N, (∑ y : ZMod N, indS A₁ y * indS A₂ (x - y)) * indS A₃ x

def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (N : ℕ) [NeZero N], Nat.Prime N →
      ∀ (d : ℕ) (Γ : Finset (ZMod N → ℂ)) (ρ : (ZMod N → ℂ) → ℝ)
        (δ α₁ α₂ α₃ : ℝ) (A₁ A₂ A₃ : Finset (ZMod N)),
        let B : Finset (ZMod N) := bohrSet N Γ ρ
        let Bδ : Finset (ZMod N) := bohrSet N Γ (fun γ => δ * ρ γ)
        let α : ℝ := min (min c α₁) (min α₂ α₃)
        Γ.card = d →
        (∀ γ ∈ Γ, 0 ≤ ρ γ ∧ ρ γ ≤ 2) →
        IsRegularBohr N Γ ρ →
        IsRegularBohr N Γ (fun γ => δ * ρ γ) →
        A₁ ⊆ B →
        A₂ ⊆ B →
        A₃ ⊆ Bδ →
        (A₁.card : ℝ) = α₁ * (B.card : ℝ) →
        (A₂.card : ℝ) = α₂ * (B.card : ℝ) →
        (A₃.card : ℝ) = α₃ * (Bδ.card : ℝ) →
        (d : ℝ) ≤ Real.exp (c * (Lsh α) ^ 2) →
        c * (d : ℝ)⁻¹ * α / 4 ≤ δ →
        δ ≤ c * (d : ℝ)⁻¹ * α →
        ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
          (C₃ * α₁ * α₂ * α₃ * (B.card : ℝ) * (Bδ.card : ℝ) ≤ innerCount A₁ A₂ A₃ ∨
            ∃ (Γ' : Finset (ZMod N → ℂ)) (ρ' : (ZMod N → ℂ) → ℝ),
              let B' : Finset (ZMod N) := bohrSet N Γ' ρ'
              (∀ γ ∈ Γ', 0 ≤ ρ' γ ∧ ρ' γ ≤ 2) ∧
              IsRegularBohr N Γ' ρ' ∧
              (Γ'.card : ℝ) ≤ (d : ℝ) + C₁ * Lsh α * α⁻¹ ∧
              Real.exp (-(C₂ * (Lsh α) ^ 2 * ((d : ℝ) + Lsh α * α⁻¹))) * (B.card : ℝ) ≤ (B'.card : ℝ) ∧
              ∃ x : ZMod N,
                (((A₁.image fun a => a - x) ∩ B').card : ℝ) ≥ (1 + c) * α₁ * (B'.card : ℝ) ∨
                (((A₂.image fun a => a - x) ∩ B').card : ℝ) ≥ (1 + c) * α₂ * (B'.card : ℝ))

end Audit.A3491s18
