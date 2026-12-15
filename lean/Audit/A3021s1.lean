import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3021s1

def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [LieRing G] [Module ℂ G] [LieAlgebra ℂ G] [FiniteDimensional ℂ G]
    (h : Submodule ℂ G) (B : G → G → ℂ) (θ : G) (ω₀ : G → G)
    (ι : Type) (e f hh : ι → G),
    (∀ I : LieIdeal ℂ G, I = ⊥ ∨ I = ⊤) →
    (∀ x y z : G, B (x + y) z = B x z + B y z) →
    (∀ x y z : G, B x (y + z) = B x y + B x z) →
    (∀ (c : ℂ) (x y : G), B (c • x) y = c * B x y) →
    (∀ (c : ℂ) (x y : G), B x (c • y) = c * B x y) →
    (∀ x y : G, B x y = B y x) →
    (∀ x y z : G, B ⁅x, y⁆ z = B x ⁅y, z⁆) →
    (∀ x : G, (∀ y : G, B x y = 0) → x = 0) →
    (∀ x : G, (∀ y : G, B y x = 0) → x = 0) →
    B θ θ = 2 →
    (∀ x y : G, ω₀ (x + y) = ω₀ x + ω₀ y) →
    (∀ (c : ℂ) (x : G), ω₀ (c • x) = (starRingEnd ℂ c) • ω₀ x) →
    (∀ x : G, ω₀ (ω₀ x) = x) →
    (∀ x y : G, ω₀ ⁅x, y⁆ = ⁅ω₀ x, ω₀ y⁆) →
    (∀ i : ι, hh i ∈ h) →
    (∀ i : ι, ω₀ (e i) = - f i ∧ ω₀ (f i) = - e i ∧ ω₀ (hh i) = - hh i) →
    ∀ x y : G, (starRingEnd ℂ) (B (ω₀ x) (ω₀ y)) = B x y

end Audit.A3021s1
