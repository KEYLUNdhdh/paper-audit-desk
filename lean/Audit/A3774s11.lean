import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s11

def pointCountE (K : Type) [Field K] [Fintype K] [DecidableEq K] (c : K) : Nat :=
  (Finset.univ.filter (fun q : K × K => q.2 ^ 2 = q.1 * (q.1 - 1) * (q.1 - c ^ 2))).card

def traceA (K : Type) [Field K] [Fintype K] [DecidableEq K] (c : K) : Int :=
  (pointCountE K c : Int) - (Fintype.card K : Int) - 1

def cDeltaCount (K : Type) [Field K] [Fintype K] [DecidableEq K] (c b : K) : Nat :=
  (Finset.univ.filter (fun x : K => (x + 1) ^ ((Fintype.card K + 1) / 2) - c * x ^ ((Fintype.card K + 1) / 2) = b)).card

def omegaCount (K : Type) [Field K] [Fintype K] [DecidableEq K] (c : K) (i : Nat) : Nat :=
  (Finset.univ.filter (fun b : K => cDeltaCount K c b = i)).card

def claim_1 : Prop :=
  ∀ (p n : Nat), p.Prime → Odd p → 1 ≤ n →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K = p ^ n →
      ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 →
        ¬ IsSquare (-1 : K) →
        IsSquare (1 - c : K) →
        ¬ IsSquare (1 + c : K) →
        8 * (omegaCount K c 0 : Int) = 3 * (p ^ n : Int) + traceA K c - 21 ∧
        4 * (omegaCount K c 1 : Int) = (p ^ n : Int) - traceA K c + 1 ∧
        8 * (omegaCount K c 2 : Int) = 3 * (p ^ n : Int) + traceA K c + 19

end Audit.A3774s11
