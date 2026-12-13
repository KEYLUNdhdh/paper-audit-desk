import Mathlib

set_option autoImplicit false

namespace Audit.A3040s7

def deltaPerm (n : ℕ) (g : Equiv.Perm (Fin n)) : ℚ :=
  if g = 1 then 1 else 0

def zThreeColSc (n : ℕ) : ℚ :=
  (1 / (6 * (Nat.factorial n : ℚ))) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n), ∑ σ₃ : Equiv.Perm (Fin n),
        deltaPerm n (γ⁻¹ * σ₂ * γ * σ₂⁻¹) * deltaPerm n (γ⁻¹ * σ₃ * γ * σ₃⁻¹)
    + (1 / (2 * (Nat.factorial n : ℚ))) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        deltaPerm n (γ ^ 2 * σ * (γ⁻¹) ^ 2 * σ⁻¹)
    + (1 / (3 * (Nat.factorial n : ℚ))) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        deltaPerm n (γ ^ 3 * σ ^ 3)

def claim_1 : Prop :=
  ∀ n : ℕ, zThreeColSc n =
    (1 / (6 * (Nat.factorial n : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n), ∑ σ₃ : Equiv.Perm (Fin n),
          deltaPerm n (γ⁻¹ * σ₂ * γ * σ₂⁻¹) * deltaPerm n (γ⁻¹ * σ₃ * γ * σ₃⁻¹)
      + (1 / (2 * (Nat.factorial n : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          deltaPerm n (γ ^ 2 * σ * (γ⁻¹) ^ 2 * σ⁻¹)
      + (1 / (3 * (Nat.factorial n : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          deltaPerm n (γ ^ 3 * σ ^ 3)

end Audit.A3040s7
