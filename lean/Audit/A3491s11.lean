import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s11

def bohrSet {G C : Type*} (ev : C → G → ℂ) (Γ : Finset C) (ρ : C → ℝ) : Set G :=
  {x | ∀ γ ∈ Γ, ‖ev γ x - 1‖ < ρ γ}

def IsRegular {G C : Type*} (ev : C → G → ℂ) (Γ : Finset C) (ρ : C → ℝ) : Prop :=
  ∀ κ : ℝ, |κ| ≤ (2 : ℝ) ^ (-6 : ℤ) * (Γ.card : ℝ)⁻¹ →
    |((bohrSet ev Γ (fun γ => ρ γ * (1 + κ))).ncard : ℝ) - ((bohrSet ev Γ ρ).ncard : ℝ)| ≤
      (2 : ℝ) ^ (6 : ℤ) * (Γ.card : ℝ) * |κ| * ((bohrSet ev Γ ρ).ncard : ℝ)

def claim_1 : Prop :=
  ∀ (N : ℕ), Nat.Prime N →
    ∀ (C : Type), ∀ (ev : C → ZMod N → ℂ),
      ∀ (Γ : Finset C), ∀ (ρ : C → ℝ),
        (∀ γ, 0 ≤ ρ γ ∧ ρ γ ≤ 2) →
          ∃ lam : ℝ, (1 / 2 ≤ lam ∧ lam ≤ 1) ∧
            IsRegular ev Γ (fun γ => lam * ρ γ)

end Audit.A3491s11
