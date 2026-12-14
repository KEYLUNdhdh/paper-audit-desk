import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s4

noncomputable def etaQ {K : Type} [Field K] [Fintype K] [DecidableEq K] (a : K) : Int :=
  if a = 0 then 0 else if IsSquare a then 1 else -1
def solCount {K : Type} [Field K] [Fintype K] [DecidableEq K] (d : Nat) (c b : K) : Nat :=
  Fintype.card {x : K // (x + 1) ^ d - c * x ^ d = b}
def omegaC {K : Type} [Field K] [Fintype K] [DecidableEq K] (d : Nat) (c : K) (i : Nat) : Nat :=
  Fintype.card {b : K // solCount d c b = i}
def frobTrace {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) (q : Nat) : Int :=
  (Fintype.card {xy : K × K // xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)} : Int) - (q : Int)
def claim_1 : Prop :=
  ∀ (p n : Nat) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 →
      etaQ (-1 : K) = 1 → etaQ (1 - c ^ 2) = 1 →
      ((omegaC ((p ^ n + 1) / 2) c 0 : Rat) = (1 / 8) * ((p ^ n : Rat) + (frobTrace c (p ^ n) : Rat) + 5) ∧
       (omegaC ((p ^ n + 1) / 2) c 1 : Rat) = (1 / 4) * (3 * (p ^ n : Rat) - (frobTrace c (p ^ n) : Rat) - 5) ∧
       (omegaC ((p ^ n + 1) / 2) c 2 : Rat) = (1 / 8) * ((p ^ n : Rat) + (frobTrace c (p ^ n) : Rat) + 5))

end Audit.A3774s4
