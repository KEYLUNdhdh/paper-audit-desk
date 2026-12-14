import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s10

def absTrace {K : Type} [Field K] (m : Nat) (x : K) : K :=
  ∑ i ∈ Finset.range m, x ^ (2 ^ i)
def cDeltaLe {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : K → K) (c : K) (bound : Nat) : Prop :=
  ∀ a b : K, (Finset.univ.filter (fun x : K => F (x + a) - c * F x = b)).card ≤ bound
def claim_1 : Prop :=
  ∀ (m : Nat) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Fintype.card K = 2 ^ m →
    ∀ t : K, t ≠ 0 →
    ∀ c : K, c ≠ 0 → c ≠ 1 → absTrace m c = 1 → absTrace m (1 / c) = 1 →
      cDeltaLe (fun x : K => if x = t then 0 else if x = 0 then t ^ (Fintype.card K - 2) else x ^ (Fintype.card K - 2)) c 3

end Audit.A3475s10
