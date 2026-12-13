import Mathlib

set_option autoImplicit false

namespace Audit.A2693s3

def sizeFormula (a b c d : Nat) : Nat :=
  a ^ 3 + 3 * a * b * c + 3 * a * c * d + c ^ 3

def claim_1 : Prop :=
  ∀ k : Nat, ∀ a b c d : Nat,
    a + c = 2 ^ k →
    b + d = 2 ^ k →
    sizeFormula a b c d = 2 ^ (3 * k)

end Audit.A2693s3
