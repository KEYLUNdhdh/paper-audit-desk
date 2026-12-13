import Mathlib

set_option autoImplicit false

namespace Audit.A3132s15

def bra1 {G : Type*} [Group G] (t : G × G × G) : G × G × G :=
  (t.2.1, t.2.1⁻¹ * t.1 * t.2.1, t.2.2)

def bra2 {G : Type*} [Group G] (t : G × G × G) : G × G × G :=
  (t.1, t.2.2, t.2.2⁻¹ * t.2.1 * t.2.2)

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ τ₁ τ₂ τ₃ : Equiv.Perm (Fin n), τ₁ * τ₂ * τ₃ = 1 →
    bra1 (τ₁, τ₂, τ₃) = (τ₂, τ₂⁻¹ * τ₁ * τ₂, τ₃) ∧
    bra2 (τ₁, τ₂, τ₃) = (τ₁, τ₃, τ₃⁻¹ * τ₂ * τ₃) ∧
    bra1 (bra1 (τ₁, τ₂, τ₃)) = (τ₁, τ₂, τ₃) ∧
    bra2 (bra2 (τ₁, τ₂, τ₃)) = (τ₁, τ₂, τ₃) ∧
    bra1 (bra2 (bra1 (τ₁, τ₂, τ₃))) = bra2 (bra1 (bra2 (τ₁, τ₂, τ₃)))

end Audit.A3132s15
