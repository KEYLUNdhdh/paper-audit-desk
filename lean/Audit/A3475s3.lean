import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s3

def cDelta {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (c : K) : ℕ :=
  Finset.univ.sup fun ab : K × K => (Finset.univ.filter fun x : K => F (x + ab.1) - c * F x = ab.2).card

def claim_1 : Prop :=
  ∀ (m k p : ℕ), Nat.Prime p → 0 < m → 0 < k → m = 3 * k → p ^ m = 3 ^ m →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Fintype.card K = 3 ^ m →
      ∀ a₁ a₂ a₃ : K,
        (a₁ = 0 ∨ a₁ = 1 ∨ a₁ = -1) →
        (a₂ = 0 ∨ a₂ = 1 ∨ a₂ = -1) →
        (a₃ = 0 ∨ a₃ = 1 ∨ a₃ = -1) →
        a₁ + a₂ + a₃ ≠ 0 →
        cDelta (fun x : K => (x ^ (p ^ k) - x) ^ ((3 ^ m - 1) / 2 + 1) + a₁ * x + a₂ * x ^ (p ^ k) + a₃ * x ^ (p ^ (2 * k))) (-1) ≤ 2

end Audit.A3475s3
