import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s7

def IsPcN {E : Type*} [Field E] (Ffun : E → E) (c : E) : Prop :=
  ∀ a b : E, ∃! x : E, Ffun (x + a) - c * Ffun x = b

def claim_1 : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (m n : ℕ),
  ∀ (K E : Type) [Field K] [Field E] [Fintype K] [Fintype E] [Algebra K E],
  Fintype.card K = p ^ m →
  Fintype.card E = (p ^ m) ^ n →
  ∀ (L : E ≃ₗ[K] E) (γ : E),
  γ ≠ 0 →
  Algebra.trace K E γ = 0 →
  ∀ c : E, c ≠ 1 →
  Algebra.trace K E (L γ / (1 - c)) = 0 →
  IsPcN (fun x : E => L x + L γ * algebraMap K E ((Algebra.trace K E x) ^ (Fintype.card K - 1))) c

end Audit.A3475s7
