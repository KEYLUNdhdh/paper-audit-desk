import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3421s18

def granularity (k m : Nat) : Nat :=
  if k ≤ m then 4 else 2

def minimumAbsoluteCorrelation
    (c uMin uMax : Int) (g : Nat) : Int :=
  if -c ≤ uMin then
    c + uMin
  else if -c ≥ uMax then
    c + uMax
  else
    Int.natAbs ((-c - uMin).emod (g : Int))

def claim_1 : Prop :=
  ∀ (N k m : Nat) (c uMin uMax : Int),
    1 ≤ k ∧ k < N ∧ m < N →
    let g := granularity k m
    minimumAbsoluteCorrelation c uMin uMax g =
      if -c ≤ uMin then
        c + uMin
      else if -c ≥ uMax then
        c + uMax
      else
        Int.natAbs ((-c - uMin).emod (g : Int))

end Audit.A3421s18
