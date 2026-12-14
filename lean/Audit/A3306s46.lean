import Mathlib

set_option autoImplicit false

namespace Audit.A3306s46

def IncompleteLeRecurrence (m : Nat) (W : Nat → Int) : Prop :=
  1 ≤ m ∧
  W 0 = 1 ∧
  ∀ n : Nat, 1 ≤ n →
    W (3 * n) =
      -∑ k ∈ Finset.Icc (max (n - m) 0) (n - 1),
        (Nat.choose (3 * n) (3 * k) : Int) * W (3 * k)

def claim_1 : Prop :=
  ∀ m : Nat, ∀ W : Nat → Int, IncompleteLeRecurrence m W →
    ∀ n : Nat, 1 ≤ n →
      W (3 * n) =
        -∑ k ∈ Finset.Icc (max (n - m) 0) (n - 1),
          (Nat.choose (3 * n) (3 * k) : Int) * W (3 * k)

end Audit.A3306s46
