import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s8

def IsQPolynomial (F : Type) [Field F] (q : ℕ) (f : F → F) : Prop :=
  ∃ m : ℕ, ∃ a : Fin m → F, ∀ x : F, f x = ∑ i : Fin m, a i * x ^ (q ^ i.val)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (q n : ℕ),
    n > 0 →
    Fintype.card F = q ^ n →
    ∀ (L₁ L₂ : F → F) (ρ : F ≃+* F),
      IsQPolynomial F q L₁ →
      IsQPolynomial F q L₂ →
      Function.Bijective L₁ →
      Function.Bijective L₂ →
      ({f : F → F | ∃ b : F, ∀ x : F, f x = b * x} : Set (F → F)) =
      ({f : F → F | ∃ a : F, ∀ x : F, f x = L₁ (ρ a * L₂ x)} : Set (F → F)) →
      ∃ (c d : F) (r : ℕ), c ≠ 0 ∧ d ≠ 0 ∧ r < n ∧
        (∀ x : F, L₁ x = c * x ^ (q ^ r)) ∧
        (∀ x : F, L₂ x = d * x ^ (q ^ (n - r)))

end Audit.A3075s8
