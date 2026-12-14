import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s6

def trace2 (m : ℕ) {K : Type} [Field K] (y : K) : K :=
  ∑ i ∈ Finset.range (2 * m), y ^ (2 ^ i)

def polyF (m k : ℕ) {K : Type} [Field K] (γ : K) (x : K) : K :=
  x + γ * trace2 m (x ^ (2 ^ k + 1))

def IsPcN {K : Type} [Field K] (F : K → K) (c : K) : Prop :=
  ∀ a : K, Function.Bijective fun x : K => F (x + a) - c * F x

def claim_1 : Prop :=
  ∀ m k : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    Fintype.card K = 2 ^ (2 * m) →
    ∀ γ c : K,
      γ ^ Nat.gcd (2 ^ k + 1) (2 ^ (2 * m) - 1) = 1 →
      c ≠ 1 →
      (c = 0 ∨ c ^ Nat.gcd (2 ^ k + 1) (2 ^ (2 * m) - 1) = 1) →
      IsPcN (polyF m k γ) c

end Audit.A3475s6
