import Mathlib

set_option autoImplicit false

namespace Audit.A2708s24

def Nge (m k : ℕ) : ℕ := m

def MB (m k B : ℕ) : ℕ := Nge m k - Nge m (B * k)

def claim_1 : Prop :=
  ∀ (m m' : ℕ) (k B X : ℕ) (n α ℓ D : ℝ),
    0 < α →
    0 < ℓ →
    0 < D →
    MB m' k B ≥ k * X →
    X > α * Real.exp (-2 * ℓ * B * D) * n / (2 * B) →
    MB m' k B > α * Real.exp (-2 * ℓ * B * D) * n / (2 * B)

end Audit.A2708s24
