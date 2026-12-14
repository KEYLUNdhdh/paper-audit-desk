import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s6

def etaQ (K : Type) [Field K] [Fintype K] [DecidableEq K] (x : K) : Int :=
  if x = 0 then 0 else if Exists (fun r : K => r * r = x) then 1 else -1
def solCount (K : Type) [Field K] [Fintype K] [DecidableEq K] (c : K) (d : Nat) (b : K) : Nat :=
  (Finset.univ.filter (fun x : K => (x + 1) ^ d - c * x ^ d = b)).card
def omegaOf (K : Type) [Field K] [Fintype K] [DecidableEq K] (c : K) (d : Nat) (i : Nat) : Nat :=
  (Finset.univ.filter (fun b : K => solCount K c d b = i)).card
def aOf (K : Type) [Field K] [Fintype K] [DecidableEq K] (c : K) (N : Nat) : Int :=
  ((Finset.univ.filter (fun xy : K × K => xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2))).card : Int) - (N : Int)
def extra1 (K : Type) [Field K] [Fintype K] [DecidableEq K] (c : K) : Int :=
  if etaQ K 2 = 1 ∧ etaQ K c = 1 then 0 else if etaQ K c = -1 then 1 else if etaQ K 2 = -1 ∧ etaQ K c = 1 then 2 else 0
def extra3 (K : Type) [Field K] [Fintype K] [DecidableEq K] (c : K) : Int :=
  if etaQ K 2 = 1 ∧ etaQ K c = 1 then 2 else if etaQ K c = -1 then 1 else if etaQ K 2 = -1 ∧ etaQ K c = 1 then 0 else 0
def claim_1 : Prop :=
  ∀ (p n : Nat) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 →
    etaQ K (-1) = 1 → etaQ K (1 - c) = -1 → etaQ K (1 + c) = 1 →
    (omegaOf K c ((p ^ n + 1) / 2) 1 : Rat) = (1 / 4) * ((p ^ n : Rat) + (aOf K c (p ^ n) : Rat) + 1) + (extra1 K c : Rat) ∧
    (omegaOf K c ((p ^ n + 1) / 2) 2 : Rat) = (1 / 4) * ((p ^ n : Rat) - (aOf K c (p ^ n) : Rat) - 7) ∧
    (omegaOf K c ((p ^ n + 1) / 2) 3 : Rat) = (extra3 K c : Rat) ∧
    (omegaOf K c ((p ^ n + 1) / 2) 4 : Rat) = (1 / 16) * ((p ^ n : Rat) + (aOf K c (p ^ n) : Rat) - 3 + 4 * (etaQ K 2 : Rat) * (1 + (etaQ K c : Rat))) ∧
    (omegaOf K c ((p ^ n + 1) / 2) 0 : Rat) = (p ^ n : Rat) - ((omegaOf K c ((p ^ n + 1) / 2) 1 : Rat) + (omegaOf K c ((p ^ n + 1) / 2) 2 : Rat) + (omegaOf K c ((p ^ n + 1) / 2) 3 : Rat) + (omegaOf K c ((p ^ n + 1) / 2) 4 : Rat))

end Audit.A3774s6
