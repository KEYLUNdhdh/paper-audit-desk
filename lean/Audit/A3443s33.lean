import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s33

structure CodeOver (F : Type) where
  length : Nat
  dimension : Nat
  minDistance : Nat
  weightDistribution : Nat → Nat

def claim_1 : Prop :=
  ∃ p : Nat, p.Prime ∧
  ∃ s : Nat, s = 1 ∧ p = 3 ∧
  ∃ m : Nat, m = 4 ∧
  ∃ r : Nat, r = 81 ∧
  ∃ N : Nat, N = 4 ∧
  ∃ c : CodeOver (ZMod 3),
    c.length = 20 ∧
    c.dimension = 4 ∧
    c.minDistance = 12 ∧
    (∀ w : Nat, c.weightDistribution w =
      match w with
      | 0 => 1
      | 12 => 60
      | 18 => 20
      | _ => 0) ∧
    c.weightDistribution ≠ (fun w : Nat =>
      match w with
      | 0 => 1
      | 12 => 40
      | 15 => 40
      | _ => 0)

end Audit.A3443s33
