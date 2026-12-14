import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s4

def deltaF {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (a b : K) : ℕ :=
  Fintype.card {x : K // F (x + a) - F x = b}
def omegaCount {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (i : ℕ) : ℕ :=
  Fintype.card {b : K // deltaF F 1 b = i}
def LocallyAPN {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) : Prop :=
  (∀ b : K, b ∉ (⊥ : Subfield K) → deltaF F 1 b ≤ 2) ∧
  ∃ b : K, b ∉ (⊥ : Subfield K) ∧ deltaF F 1 b = 2
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (m k : ℕ),
    0 < m → 0 < k → Nat.gcd k (2 ^ m + 1) = 1 →
    Fintype.card K = (2 ^ m) ^ 2 →
    let F : K → K := fun x => x ^ (k * (2 ^ m - 1))
    LocallyAPN F ∧
    ((Even m →
      (omegaCount F 0 : ℤ) = (2 : ℤ) ^ (2 * m - 1) + (2 : ℤ) ^ (m - 1) - 2 ∧
      (omegaCount F 2 : ℤ) = (2 : ℤ) ^ (2 * m - 1) - (2 : ℤ) ^ (m - 1) + 1 ∧
      (omegaCount F (2 ^ m - 2) : ℤ) = 1) ∧
    (Odd m →
      (omegaCount F 0 : ℤ) = (2 : ℤ) ^ (2 * m - 1) + (2 : ℤ) ^ (m - 1) - 1 ∧
      (omegaCount F 2 : ℤ) = (2 : ℤ) ^ (2 * m - 1) - (2 : ℤ) ^ (m - 1) - 1 ∧
      (omegaCount F 4 : ℤ) = 1 ∧
      (omegaCount F (2 ^ m - 2) : ℤ) = 1))

end Audit.A3394s4
