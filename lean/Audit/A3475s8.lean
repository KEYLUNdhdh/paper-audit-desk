import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s8

def absoluteTrace (K : Type) [Field K] (m : Nat) (x : K) : K :=
  ∑ i : Fin m, x ^ (2 ^ (i : Nat))

def cDeltaLE (K : Type) [Field K] [Fintype K]
    (F : K → K) (c : K) (delta : Nat) : Prop :=
  by
    classical
    exact ∀ a b, (Finset.univ.filter (fun x => F (x + a) - c * F x = b)).card ≤ delta

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K],
    CharP K 2 →
    ∀ (m k : Nat),
      0 < m →
      0 < k →
      Nat.card K = 2 ^ m →
      Odd (m / Nat.gcd m k) →
      ∀ γ : K,
        γ ≠ 0 →
        ∀ c : K,
          c ^ (2 ^ Nat.gcd m k) = c →
          c ≠ 1 →
          cDeltaLE K
            (fun x => x ^ (2 ^ k + 1) + γ * absoluteTrace K m x) c 2

end Audit.A3475s8
