import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s36

structure CodeOver (F : Type) where
  length : Nat
  dimension : Nat
  minDistance : Nat
  weightDistribution : Nat → Nat

def claim_1 : Prop :=
  ∃ p : Nat, p.Prime ∧
  ∃ s : Nat, s = 2 ∧ p = 2 ∧
  ∃ m : Nat, m = 6 ∧
  ∃ r : Nat, r = 4096 ∧
  ∃ N : Nat, N = 9 ∧
  ∃ c : CodeOver (ZMod 4),
    c.length = 455 ∧
    c.dimension = 6 ∧
    c.minDistance = 336 ∧
    (∀ w : Nat, c.weightDistribution w =
      match w with
      | 0 => 1
      | 336 => 2730
      | 352 => 1365
      | _ => 0)

end Audit.A3443s36
