import Mathlib

set_option autoImplicit false

namespace Audit.A3348s103

def binom (a k : Nat) : Int :=
  (a.choose k : Int)

def residue (k p : Nat) : Nat :=
  k % p

def claim_1 : Prop :=
  ∀ (a k p : Nat),
    p.Prime ∧ 0 < a ∧ 0 < k →
    (∑ j ∈ Finset.range (k + 1),
        -((-1 : Int) ^ (j / p)) * binom a (j / p) : Int) =
      -((p : Int)) * ((-1 : Int) ^ (k / p)) * binom (a - 1) (k / p) +
        (((p - 1 : Int) - (residue k p : Int)) *
          ((-1 : Int) ^ (k / p)) * binom a (k / p))

end Audit.A3348s103
