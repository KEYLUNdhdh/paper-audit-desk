import Mathlib

set_option autoImplicit false

namespace Audit.A3040s9

def deltaG {n : ℕ} (x : Equiv.Perm (Fin n)) : ℚ :=
  if x = 1 then 1 else 0

def Z4sc (n : ℕ) : ℚ :=
  (1 : ℚ) / (24 * (Nat.factorial n : ℚ)) *
    (∑ γ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
      ∑ σ₃ : Equiv.Perm (Fin n), ∑ σ₄ : Equiv.Perm (Fin n),
        deltaG (γ⁻¹ * σ₂ * γ * σ₂⁻¹) *
        deltaG (γ⁻¹ * σ₃ * γ * σ₃⁻¹) *
        deltaG (γ⁻¹ * σ₄ * γ * σ₄⁻¹))
  + (1 : ℚ) / (4 * (Nat.factorial n : ℚ)) *
    (∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n),
      ∑ σ₂ : Equiv.Perm (Fin n),
        deltaG (γ * σ₁ * γ⁻¹ * σ₁⁻¹) *
        deltaG (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹))
  + (1 : ℚ) / (3 * (Nat.factorial n : ℚ)) *
    (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        deltaG (γ ^ 3 * σ * (γ ^ 3)⁻¹ * σ⁻¹))
  + (1 : ℚ) / (8 * (Nat.factorial n : ℚ)) *
    (∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n),
      ∑ σ₂ : Equiv.Perm (Fin n),
        deltaG (σ₁ ^ 2 * γ ^ 2) *
        deltaG (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹))
  + (1 : ℚ) / (4 * (Nat.factorial n : ℚ)) *
    (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        deltaG (σ ^ 4 * γ ^ 4))

def claim_1 : Prop :=
  ∀ n : ℕ, Z4sc n =
    (1 : ℚ) / (24 * (Nat.factorial n : ℚ)) *
      (∑ γ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        ∑ σ₃ : Equiv.Perm (Fin n), ∑ σ₄ : Equiv.Perm (Fin n),
          deltaG (γ⁻¹ * σ₂ * γ * σ₂⁻¹) *
          deltaG (γ⁻¹ * σ₃ * γ * σ₃⁻¹) *
          deltaG (γ⁻¹ * σ₄ * γ * σ₄⁻¹))
    + (1 : ℚ) / (4 * (Nat.factorial n : ℚ)) *
      (∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n),
        ∑ σ₂ : Equiv.Perm (Fin n),
          deltaG (γ * σ₁ * γ⁻¹ * σ₁⁻¹) *
          deltaG (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹))
    + (1 : ℚ) / (3 * (Nat.factorial n : ℚ)) *
      (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          deltaG (γ ^ 3 * σ * (γ ^ 3)⁻¹ * σ⁻¹))
    + (1 : ℚ) / (8 * (Nat.factorial n : ℚ)) *
      (∑ γ : Equiv.Perm (Fin n), ∑ σ₁ : Equiv.Perm (Fin n),
        ∑ σ₂ : Equiv.Perm (Fin n),
          deltaG (σ₁ ^ 2 * γ ^ 2) *
          deltaG (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹))
    + (1 : ℚ) / (4 * (Nat.factorial n : ℚ)) *
      (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          deltaG (σ ^ 4 * γ ^ 4))

end Audit.A3040s9
