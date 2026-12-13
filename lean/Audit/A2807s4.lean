import Mathlib

set_option autoImplicit false

namespace Audit.A2807s4

def brScalar {k B : Type*} [Field k] [Ring B] [Algebra k B]
    (s : k) (X Y : B) : B :=
  X * Y - s • (Y * X)

def claim_1 : Prop :=
  ∀ (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (θ : ℕ) (A : Type*) [Ring A] [Algebra k A]
    (I : Ideal A) [I.IsTwoSided]
    (p : Fin θ)
    (χ : (Fin θ →₀ ℕ) → (Fin θ →₀ ℕ) → kˣ)
    (Ep : A ⧸ I) (adp : (A ⧸ I) →ₗ[k] (A ⧸ I))
    (Y Z : A ⧸ I) (β γ : Fin θ →₀ ℕ),
  adp Y = 0 →
  brScalar ((χ (Finsupp.single p 1 + γ) β : kˣ) : k) (adp Z) Y =
    adp (brScalar ((χ γ β : kˣ) : k) Z Y) ∧
  ((χ (Finsupp.single p 1) β : kˣ) * (χ β (Finsupp.single p 1) : kˣ) = 1 →
  ((χ (Finsupp.single p 1) β : kˣ) : k) •
      brScalar ((χ β (Finsupp.single p 1 + γ) : kˣ) : k) Y (adp Z) =
    adp (brScalar ((χ β γ : kˣ) : k) Y Z))

end Audit.A2807s4
