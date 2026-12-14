import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s7

def deltaF {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (a b : K) : ℕ :=
  Fintype.card {x : K // F (x + a) - F x = b}
def omegaCount {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (i : ℕ) : ℕ :=
  Fintype.card {b : K // deltaF F 1 b = i}
def LocallyAPN {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) : Prop :=
  (∀ b : K, b ∉ (⊥ : Subfield K) → deltaF F 1 b ≤ 2) ∧
  ∃ b : K, b ∉ (⊥ : Subfield K) ∧ deltaF F 1 b = 2
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (p m k : ℕ),
    Nat.Prime p → p % 2 = 1 → 0 < m → 0 < k →
    Nat.gcd k (p ^ m + 1) = 1 →
    Fintype.card K = (p ^ m) ^ 2 →
    let F : K → K := fun x => x ^ (k * (p ^ m - 1))
    LocallyAPN F ∧
    (((p ^ m) % 3 = 2 →
      (omegaCount F 0 : ℤ) = (((p ^ m : ℤ) ^ 2 - 1) / 2) - ((p ^ m : ℤ) - 1) ∧
      (omegaCount F 1 : ℤ) = 3 * ((p ^ m : ℤ) - 1) ∧
      (omegaCount F 2 : ℤ) = (((p ^ m : ℤ) ^ 2 - 1) / 2) - 2 * (p ^ m : ℤ) ∧
      (omegaCount F 3 : ℤ) = 2 ∧
      (omegaCount F (p ^ m - 2) : ℤ) = 1) ∧
    ((p ^ m) % 3 ≠ 2 →
      (omegaCount F 0 : ℤ) = (((p ^ m : ℤ) ^ 2 - 1) / 2) - ((p ^ m : ℤ) + 1) ∧
      (omegaCount F 1 : ℤ) = 3 * (p ^ m : ℤ) - 1 ∧
      (omegaCount F 2 : ℤ) = (((p ^ m : ℤ) ^ 2 - 1) / 2) - 2 * ((p ^ m : ℤ) - 1) ∧
      (omegaCount F (p ^ m - 2) : ℤ) = 1))

end Audit.A3394s7
