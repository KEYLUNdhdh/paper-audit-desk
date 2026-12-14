import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s8

def tr1 {K : Type*} [Field K] (m : ℕ) (x : K) : K :=
  ∑ i ∈ Finset.range m, x ^ (2 ^ i)
def func1 {K : Type*} [Field K] (m k : ℕ) (γ x : K) : K :=
  x ^ (2 ^ k + 1) + γ * tr1 m x
def preCount {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (c a b : K) : ℕ :=
  (Finset.univ.filter fun x => F (x + a) - c * F x = b).card
def claim_1 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k → Odd (m / Nat.gcd m k) →
    ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K], Fintype.card K = 2 ^ m →
      ∀ γ : K, γ ≠ 0 →
        ∀ c : K, c ^ (2 ^ (Nat.gcd m k)) = c → c ≠ 1 →
          ∀ a b : K, preCount (func1 m k γ) c a b ≤ 2

end Audit.A3475s8
