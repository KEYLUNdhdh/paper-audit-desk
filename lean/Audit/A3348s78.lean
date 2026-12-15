import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s78

def zeroCountIn (F : Type) [Field F] [DecidableEq F] (D : Finset F) (p : Polynomial F) : ℕ :=
  (D.filter fun x => Polynomial.eval x p = 0).card

def isDeepHolePolynomial (F : Type) [Field F] [DecidableEq F] (D : Finset F) (k : ℕ) (p : Polynomial F) : Prop :=
  (∀ v : Polynomial F, v.natDegree < k →
    D.card - k ≤ D.card - zeroCountIn F D (p - v)) ∧
  (∃ v : Polynomial F, v.natDegree < k ∧
    D.card - zeroCountIn F D (p - v) = D.card - k)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ),
    1 ≤ k → k ≤ D.card →
    Nat.card {p : Polynomial F // p.natDegree = k ∧ p.natDegree < D.card ∧
      isDeepHolePolynomial F D k p} =
    (Fintype.card F - 1) * (Fintype.card F) ^ k

end Audit.A3348s78
