import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s46

def IncompleteGeRecurrence (m : Nat) (W : Nat → Int) : Prop :=
  1 ≤ m ∧
  W 0 = 1 ∧
  (∀ j : Nat, 1 ≤ j → 3 * j ≤ 3 * m - 3 → W (3 * j) = 0) ∧
  ∀ n : Nat, m ≤ n →
    W (3 * n) =
      -∑ k ∈ Finset.range (n - m + 1),
        (Nat.choose (3 * n) (3 * k) : Int) * W (3 * k)

def claim_1 : Prop :=
  ∀ m : Nat, ∀ W : Nat → Int, IncompleteGeRecurrence m W →
    ∀ n : Nat, m ≤ n →
      W (3 * n) =
        -∑ k ∈ Finset.range (n - m + 1),
          (Nat.choose (3 * n) (3 * k) : Int) * W (3 * k)

end Audit.A3306s46
