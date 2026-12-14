import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s11

def claim_1 : Prop :=
  ∀ (p m n : Nat) (Ks Kn : Type) [Field Ks] [Field Kn] [Fintype Ks] [Fintype Kn]
      [DecidableEq Ks] [DecidableEq Kn] [Algebra Ks Kn],
    Nat.Prime p → Fintype.card Ks = p ^ m → Fintype.card Kn = (Fintype.card Ks) ^ n →
    ∀ (phi psi : Kn → Kn) (g h : Polynomial Kn),
      (∀ x : Kn, ∃ z : Ks, z ≠ 0 ∧ algebraMap Ks Kn z = Polynomial.eval (psi x) h) →
      ((Function.Bijective (fun x : Kn => Polynomial.eval (psi x) h * phi x + Polynomial.eval (psi x) g)) ↔
        ({x : Kn | phi x = 0 ∧ psi x = 0} = {0} ∧
          Set.BijOn (fun x : Kn => Polynomial.eval x h * phi x + psi (Polynomial.eval x g)) (Set.range psi) (Set.range psi)))

end Audit.A3475s11
