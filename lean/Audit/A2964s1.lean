import Mathlib

set_option autoImplicit false

namespace Audit.A2964s1

def IrredChar {K : Type*} [Group K] (α : K → K → ℂ) (χ : K → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : K → Matrix (Fin d) (Fin d) ℂ),
    0 < d ∧
    ρ 1 = 1 ∧
    (∀ a b : K, ρ a * ρ b = α a b • ρ (a * b)) ∧
    (∀ a : K, χ a = (ρ a).trace) ∧
    (∀ M : Matrix (Fin d) (Fin d) ℂ,
      (∀ a : K, M * ρ a = ρ a * M) → ∃ c : ℂ, M = c • 1)

def claim_1 : Prop :=
  ∀ (K : Type) [Group K] [Fintype K] (n : ℕ) (hn : n ≠ 0) (α : K → K → ℂ),
    (∀ a b c : K, α a b * α (a * b) c = α b c * α a (b * c)) →
    (∀ a : K, α 1 a = 1 ∧ α a 1 = 1) →
    (∀ a b : K, ∃ m : ℤ,
      α a b = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))) ^ m) →
    ∀ χ₁ χ₂ : K → ℂ,
      IrredChar α χ₁ →
      IrredChar α χ₂ →
      (1 / (Fintype.card K : ℂ)) *
        ∑ a : K, χ₁ a * star (χ₂ a) = if χ₁ = χ₂ then 1 else 0

end Audit.A2964s1
