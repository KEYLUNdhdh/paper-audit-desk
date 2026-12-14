import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s12

def claim_1 : Prop :=
  ∀ (m n : ℕ) (Fq K : Type*) [Field Fq] [Field K] [Fintype Fq] [Fintype K] [Algebra Fq K],
    Fintype.card Fq = 2 ^ m → Fintype.card K = (Fintype.card Fq) ^ n →
  ∀ φ ψ : K →ₗ[Fq] K,
  ∀ g h : Polynomial K,
    (∀ x : K, (∃ y : K, ψ y = x) → ∃ z : Fq, z ≠ 0 ∧ Polynomial.eval x h = algebraMap Fq K z) →
  ∀ α : K, α ≠ 0 →
    (∀ x : K, (φ x = 0 ∧ ψ x = 0) ↔ (x = 0 ∨ x = α)) →
    Set.BijOn (fun x => Polynomial.eval x h * φ x + ψ (Polynomial.eval x g)) (Set.range ψ) (Set.range ψ) →
    ∀ y : K, Nat.card {x : K // Polynomial.eval (ψ x) h * φ x + Polynomial.eval (ψ x) g = y} = 2

end Audit.A3475s12
