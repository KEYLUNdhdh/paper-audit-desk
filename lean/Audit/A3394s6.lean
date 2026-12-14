import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s6

def betaF {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (a b : K) : ℕ :=
  Fintype.card {xy : K × K // F xy.1 - F xy.2 = b ∧ F (xy.1 + a) - F (xy.2 + a) = b}
def nuCount {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (i : ℕ) : ℕ :=
  Fintype.card {b : K // b ≠ 0 ∧ betaF F 1 b = i}
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (m k : ℕ),
    0 < m → 0 < k → Nat.gcd k (2 ^ m + 1) = 1 →
    Fintype.card K = (2 ^ m) ^ 2 →
    let F : K → K := fun x => x ^ (k * (2 ^ m - 1))
    ((Even m →
      (nuCount F 0 : ℤ) = (2 : ℤ) ^ (2 * m - 1) + (2 : ℤ) ^ (m - 1) - 2 ∧
      (nuCount F 2 : ℤ) = (2 : ℤ) ^ (2 * m - 1) - (2 : ℤ) ^ (m - 1) + 1) ∧
    (Odd m →
      (nuCount F 0 : ℤ) = (2 : ℤ) ^ (2 * m - 1) + (2 : ℤ) ^ (m - 1) - 3 ∧
      (nuCount F 2 : ℤ) = (2 : ℤ) ^ (2 * m - 1) - (2 : ℤ) ^ (m - 1) - 1 ∧
      (nuCount F 4 : ℤ) = 3))

end Audit.A3394s6
