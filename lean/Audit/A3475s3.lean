import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s3

def claim_1 : Prop :=
  ∀ (p m k : ℕ) (_ : p.Prime) (_ : 0 < m) (_ : 0 < k) (_ : m = 3 * k),
    ∀ (K : Type) [Field K] [Fintype K],
      Fintype.card K = p ^ m →
      Fintype.card K = 3 ^ m →
      ∀ (a₁ a₂ a₃ : K),
        (a₁ = 0 ∨ a₁ = 1 ∨ a₁ = -1) →
        (a₂ = 0 ∨ a₂ = 1 ∨ a₂ = -1) →
        (a₃ = 0 ∨ a₃ = 1 ∨ a₃ = -1) →
        a₁ + a₂ + a₃ ≠ 0 →
        ∀ (a b : K),
          Nat.card {x : K //
            (((x + a) ^ (p ^ k) - (x + a)) ^ (((p ^ m) - 1) / 2 + 1) +
              a₁ * (x + a) + a₂ * (x + a) ^ (p ^ k) +
              a₃ * (x + a) ^ (p ^ (2 * k))) +
            ((x ^ (p ^ k) - x) ^ (((p ^ m) - 1) / 2 + 1) +
              a₁ * x + a₂ * x ^ (p ^ k) + a₃ * x ^ (p ^ (2 * k))) = b} ≤ 2

end Audit.A3475s3
