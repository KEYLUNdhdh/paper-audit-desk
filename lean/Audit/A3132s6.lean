import Mathlib

set_option autoImplicit false

namespace Audit.A3132s6

def deltaFn {n : ℕ} (g : Equiv.Perm (Fin n)) : ℚ := if g = 1 then 1 else 0
def claim_1 : Prop := ∀ n : ℕ,
  ((1 / ((Nat.factorial n : ℚ) ^ 2)) *
    ∑ γ1 : Equiv.Perm (Fin n), ∑ γ2 : Equiv.Perm (Fin n),
    ∑ σ1 : Equiv.Perm (Fin n), ∑ σ2 : Equiv.Perm (Fin n),
    ∑ σ3 : Equiv.Perm (Fin n),
    deltaFn (γ1 * σ1 * γ2 * σ1⁻¹) * deltaFn (γ1 * σ2 * γ2 * σ2⁻¹) * deltaFn (γ1 * σ3 * γ2 * σ3⁻¹) =
  (1 / ((Nat.factorial n : ℚ) ^ 2)) *
    ∑ γ2 : Equiv.Perm (Fin n),
    ∑ σ1 : Equiv.Perm (Fin n), ∑ σ2 : Equiv.Perm (Fin n),
    ∑ σ3 : Equiv.Perm (Fin n),
    deltaFn (σ1 * γ2⁻¹ * σ1⁻¹ * σ2 * γ2 * σ2⁻¹) * deltaFn (σ1 * γ2⁻¹ * σ1⁻¹ * σ3 * γ2 * σ3⁻¹)) ∧
  ((1 / ((Nat.factorial n : ℚ) ^ 2)) *
    ∑ γ1 : Equiv.Perm (Fin n), ∑ γ2 : Equiv.Perm (Fin n),
    ∑ σ1 : Equiv.Perm (Fin n), ∑ σ2 : Equiv.Perm (Fin n),
    ∑ σ3 : Equiv.Perm (Fin n),
    deltaFn (γ1 * σ1 * γ2 * σ1⁻¹) * deltaFn (γ1 * σ2 * γ2 * σ2⁻¹) * deltaFn (γ1 * σ3 * γ2 * σ3⁻¹) =
  (1 / (Nat.factorial n : ℚ)) *
    ∑ γ : Equiv.Perm (Fin n),
    ∑ τ1 : Equiv.Perm (Fin n), ∑ τ2 : Equiv.Perm (Fin n),
    deltaFn (γ * τ1 * γ⁻¹ * τ1⁻¹) * deltaFn (γ * τ2 * γ⁻¹ * τ2⁻¹)) ∧
  ((1 / (Nat.factorial n : ℚ)) *
    ∑ γ : Equiv.Perm (Fin n),
    ∑ τ1 : Equiv.Perm (Fin n), ∑ τ2 : Equiv.Perm (Fin n),
    deltaFn (γ * τ1 * γ⁻¹ * τ1⁻¹) * deltaFn (γ * τ2 * γ⁻¹ * τ2⁻¹) =
  (1 / (Nat.factorial n : ℚ)) *
    ∑ γ : Equiv.Perm (Fin n),
    ∑ τ0 : Equiv.Perm (Fin n), ∑ τ1 : Equiv.Perm (Fin n), ∑ τ2 : Equiv.Perm (Fin n),
    deltaFn (γ * τ1 * γ⁻¹ * τ1⁻¹) * deltaFn (γ * τ2 * γ⁻¹ * τ2⁻¹) * deltaFn (τ0 * τ1 * τ2)) ∧
  ((1 / (Nat.factorial n : ℚ)) *
    ∑ γ : Equiv.Perm (Fin n),
    ∑ τ0 : Equiv.Perm (Fin n), ∑ τ1 : Equiv.Perm (Fin n), ∑ τ2 : Equiv.Perm (Fin n),
    deltaFn (γ * τ1 * γ⁻¹ * τ1⁻¹) * deltaFn (γ * τ2 * γ⁻¹ * τ2⁻¹) * deltaFn (τ0 * τ1 * τ2) =
  (1 / (Nat.factorial n : ℚ)) *
    ∑ γ : Equiv.Perm (Fin n),
    ∑ τ0 : Equiv.Perm (Fin n), ∑ τ1 : Equiv.Perm (Fin n), ∑ τ2 : Equiv.Perm (Fin n),
    deltaFn (γ * τ0 * γ⁻¹ * τ0⁻¹) * deltaFn (γ * τ1 * γ⁻¹ * τ1⁻¹) * deltaFn (γ * τ2 * γ⁻¹ * τ2⁻¹) * deltaFn (τ0 * τ1 * τ2))

end Audit.A3132s6
