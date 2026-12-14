import Mathlib

set_option autoImplicit false

namespace Audit.A3306s5

def LehmerEulerRecurrence (W : Nat → Int) : Prop :=
  W 0 = 1 ∧ ∀ n : Nat, 1 ≤ n →
    W (3 * n) = -∑ k ∈ Finset.range n,
      (Nat.choose (3 * n) (3 * k) : Int) * W (3 * k)

def claim_1 : Prop :=
  ∀ W : Nat → Int, LehmerEulerRecurrence W →
    (∀ n : Nat,
      W (3 * n) % 9 =
        if n = 0 then 1
        else if n % 2 = 1 then 8
        else 1) ∧
    (∀ n : Nat, W (3 * (n + 2)) % 9 = W (3 * n) % 9)

end Audit.A3306s5
