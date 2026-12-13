import Mathlib

set_option autoImplicit false

namespace Audit.A3070s3

def claim_1 : Prop :=
  ∀ (p s m u q r n : ℕ) (Fq Fr : Type*) [Field Fq] [DecidableEq Fq] [Fintype Fq] [Field Fr] [Fintype Fr] [Algebra Fq Fr]
    (α : Frˣ) (g : ℕ → Frˣ) (ni Ni : ℕ → ℕ) (a : ℕ → Fr) (ψ : Fr → ℂ) (C0 : ℕ → Finset Fr),
    Nat.Prime p → 0 < s → 0 < m → q = p ^ s → r = q ^ m → Fintype.card Fq = q → Fintype.card Fr = r →
    (∀ x : Frˣ, ∃ k : ℕ, x = α ^ k) →
    (∀ i : ℕ, i < u → g i = α ^ (Ni i)) → (∀ i : ℕ, i < u → orderOf (g i) = ni i) →
    (∀ i : ℕ, i < u → r - 1 = ni i * Ni i) →
    (∀ i : ℕ, ∀ j : ℕ, i < u → j < u → i ≠ j → Nat.gcd (ni i) (ni j) = 1) →
    n = ∏ i ∈ Finset.range u, ni i →
    (∀ i : ℕ, i < u → ∀ x : Fr, x ∈ C0 i ↔ ∃ k : ℕ, x = ((α ^ (Ni i)) ^ k : Frˣ)) →
    ((Finset.univ.filter fun t : Fin n => Algebra.trace Fq Fr (∑ i ∈ Finset.range u, a i * (g i : Fr) ^ (t : ℕ)) ≠ 0).card : ℂ) =
      ((q : ℂ) - 1) * (n : ℂ) / (q : ℂ) -
      (1 : ℂ) / (q : ℂ) * ∑ y ∈ Finset.univ.filter (fun y : Fq => y ≠ 0),
        ∏ i ∈ Finset.range u, ∑ x ∈ C0 i, ψ (algebraMap Fq Fr y * a i * x)

end Audit.A3070s3
