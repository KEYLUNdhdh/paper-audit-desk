import Mathlib

set_option autoImplicit false

namespace Audit.A3348s78

def evalDist {F : Type} [Field F] [DecidableEq F] (D : Finset F) (p v : Polynomial F) : Nat :=
  (D.filter fun x => Polynomial.eval x p ≠ Polynomial.eval x v).card

def isDeepHole {F : Type} [Field F] [DecidableEq F] (n k : Nat) (D : Finset F) (p : Polynomial F) : Prop :=
  (∀ v : Polynomial F, v.natDegree ≤ k - 1 → n - k ≤ evalDist D p v) ∧
  (∃ v : Polynomial F, v.natDegree ≤ k - 1 ∧ evalDist D p v = n - k)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] [DecidableEq F] (n k : Nat) (D : Finset F),
    D.card = n →
    0 < n →
    1 ≤ k →
    k ≤ n →
    k < n →
    (∀ p : Polynomial F, p.natDegree = k → isDeepHole n k D p) ∧
    Nat.card { p : Polynomial F // p.natDegree = k } =
      (Nat.card F - 1) * (Nat.card F) ^ k

end Audit.A3348s78
