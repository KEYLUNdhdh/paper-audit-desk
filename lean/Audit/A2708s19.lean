import Mathlib

set_option autoImplicit false

namespace Audit.A2708s19

def Nge (m k : ℕ) : ℕ := m

def MB (m k B : ℕ) : ℕ := Nge m k - Nge m (B * k)

def claim_1 : Prop :=
  ∀ (n : ℕ) (δ : ℝ) (mₖ : ℕ) (k B : ℕ),
    0 < δ →
    MB mₖ k B = Nge mₖ k - Nge mₖ (B * k) →
    (Nge mₖ k - Nge mₖ (B * k)) ≥ δ * n / 4

end Audit.A2708s19
