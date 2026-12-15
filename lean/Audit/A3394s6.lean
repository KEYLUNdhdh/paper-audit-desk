import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s6

def powMap {K : Type} [Field K] (m k : ℕ) : K → K :=
  fun x => x ^ (k * (2 ^ m - 1))

def boomerangCount {K : Type} [Field K] [Fintype K] [DecidableEq K] (m k : ℕ) (b : K) : ℕ :=
  Fintype.card {p : K × K // powMap m k p.1 - powMap m k p.2 = b ∧ powMap m k (p.1 + 1) - powMap m k (p.2 + 1) = b}

def nuOf {K : Type} [Field K] [Fintype K] [DecidableEq K] (m k i : ℕ) : ℕ :=
  Fintype.card {b : K // b ≠ 0 ∧ boomerangCount m k b = i}

def claim_1 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k → Nat.Coprime k (2 ^ m + 1) →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Fintype.card K = 2 ^ (2 * m) →
      (Even m →
        nuOf (K := K) m k 0 = 2 ^ (2 * m - 1) + 2 ^ (m - 1) - 2 ∧
        nuOf (K := K) m k 2 = 2 ^ (2 * m - 1) - 2 ^ (m - 1) + 1) ∧
      (Odd m →
        nuOf (K := K) m k 0 = 2 ^ (2 * m - 1) + 2 ^ (m - 1) - 3 ∧
        nuOf (K := K) m k 2 = 2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1 ∧
        nuOf (K := K) m k 4 = 3)

end Audit.A3394s6
