import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s38

def Ncount {K : Type*} [DecidableEq K] [Field K] [Fintype K] (k : ℕ) (b : K) (D : Finset K) : ℕ :=
  ((D.powersetCard k).filter (fun s => s.sum (fun x => x) = b)).card
def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] (p q c k : ℕ) [CharP K p]
    (a : Fin c → K) (b : K),
    Nat.Prime p → Fintype.card K = q → Function.Injective a →
    1 ≤ k → k ≤ q - c →
    (k : ℝ) > ((q : ℝ) - (c : ℝ)) / 2 →
    Ncount k b (Finset.univ \ Finset.univ.image a) =
      Ncount (q - c - k) (-b - ∑ i, a i) (Finset.univ \ Finset.univ.image a)

end Audit.A3348s38
