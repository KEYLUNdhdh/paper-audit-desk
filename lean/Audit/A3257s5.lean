import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s5

def listsLE : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | bound, len + 1 => (List.range bound).flatMap fun v => (listsLE bound len).map (v :: ·)

def compFinset (n : Nat) : Finset (List Nat) :=
  ((listsLE (n + 1) n).filter fun l => l.sum = n ∧ ∀ x ∈ l, 0 < x).toFinset

def claim_1 : Prop :=
  ∀ (S : Type) [AddCommMonoid S] (e : Nat → S) (C : List Nat → S) (n : Nat),
    e n = ∑ α ∈ compFinset n, C α

end Audit.A3257s5
