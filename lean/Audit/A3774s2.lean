import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s2

noncomputable def etaQ {K : Type} [Field K] [Fintype K] [DecidableEq K] (a : K) : Int :=
  if a = 0 then 0 else if IsSquare a then 1 else -1
def solCount {K : Type} [Field K] [Fintype K] [DecidableEq K] (d : Nat) (c b : K) : Nat :=
  Fintype.card {x : K // (x + 1) ^ d - c * x ^ d = b}
def omegaC {K : Type} [Field K] [Fintype K] [DecidableEq K] (d : Nat) (c : K) (i : Nat) : Nat :=
  Fintype.card {b : K // solCount d c b = i}
def claim_1 : Prop :=
  ∀ (p n : Nat) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    (etaQ (-1 : K) = 1 →
      ((omegaC ((p ^ n + 1) / 2) (-1 : K) 0 : Rat) = ((p ^ n : Rat) - 1) / 2 ∧
       (omegaC ((p ^ n + 1) / 2) (-1 : K) 1 : Rat) = ((p ^ n : Rat) - 3) / 2 ∧
       (omegaC ((p ^ n + 1) / 2) (-1 : K) ((p ^ n + 3) / 4) : Rat) = 2)) ∧
    (etaQ (-1 : K) = -1 →
      ((omegaC ((p ^ n + 1) / 2) (-1 : K) 0 : Rat) = (3 * (p ^ n : Rat) - 5) / 4 ∧
       (omegaC ((p ^ n + 1) / 2) (-1 : K) 2 : Rat) = ((p ^ n : Rat) - 3) / 4 ∧
       (omegaC ((p ^ n + 1) / 2) (-1 : K) ((p ^ n + 1) / 4) : Rat) = 1 ∧
       (omegaC ((p ^ n + 1) / 2) (-1 : K) ((p ^ n + 5) / 4) : Rat) = 1))

end Audit.A3774s2
