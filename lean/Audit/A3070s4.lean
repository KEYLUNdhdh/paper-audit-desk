import Mathlib

set_option autoImplicit false

namespace Audit.A3070s4

def claim_1 : Prop :=
  ∀ (p s m u q r n : ℕ) (Fq Fr : Type*) [Field Fq] [DecidableEq Fq] [Fintype Fq] [Field Fr] [Fintype Fr] [Algebra Fq Fr]
    (α : Frˣ) (g : ℕ → Frˣ) (ni Ni : ℕ → ℕ) (a : ℕ → Fr) (eta : ℕ → ℕ → ℂ) (etaBar : ℕ → ℂ) (Cj : ℕ → ℕ → Finset Fr),
    Nat.Prime p → 0 < s → 0 < m → q = p ^ s → r = q ^ m → Fintype.card Fq = q → Fintype.card Fr = r →
    (∀ x : Frˣ, ∃ k : ℕ, x = α ^ k) →
    (∀ i : ℕ, i < u → g i = α ^ (Ni i)) → (∀ i : ℕ, i < u → orderOf (g i) = ni i) →
    (∀ i : ℕ, i < u → r - 1 = ni i * Ni i) →
    (∀ i : ℕ, ∀ j : ℕ, i < u → j < u → i ≠ j → Nat.gcd (ni i) (ni j) = 1) →
    n = ∏ i ∈ Finset.range u, ni i → q = 2 →
    (∀ i : ℕ, i < u → ∀ j : ℕ, ∀ x : Fr, x ∈ Cj (Ni i) j ↔ ∃ k : ℕ, x = ((α ^ j * (α ^ (Ni i)) ^ k : Frˣ) : Fr)) →
    (∀ i : ℕ, i < u → a i = 0 → etaBar i = (ni i : ℂ)) →
    (∀ i : ℕ, i < u → ∀ j : ℕ, ∀ x : Fr, x ∈ Cj (Ni i) j → etaBar i = eta (Ni i) j) →
    ((Finset.univ.filter fun t : Fin n => Algebra.trace Fq Fr (∑ i ∈ Finset.range u, a i * (g i : Fr) ^ (t : ℕ)) ≠ 0).card : ℂ) =
      (n : ℂ) / 2 - (1 : ℂ) / 2 * ∏ i ∈ Finset.range u, etaBar i

end Audit.A3070s4
