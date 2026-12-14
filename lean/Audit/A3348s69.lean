import Mathlib

set_option autoImplicit false

namespace Audit.A3348s69

def claim_1 : Prop :=
  ∀ (F : Type) (_ : Field F) (k : Nat) (p : Polynomial F),
    p ≠ 0 →
    p.degree ≤ ((k - 1 : Nat) : WithBot Nat) →
    Set.ncard {x : F | Polynomial.eval x p = 0} ≤ k - 1

end Audit.A3348s69
