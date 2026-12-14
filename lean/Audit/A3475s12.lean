import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s12

def isTwoToOne {K : Type} [Field K] [Fintype K] [DecidableEq K] (f : K → K) : Prop :=
  ∀ y : K, (Finset.univ.filter (fun x : K => f x = y)).card = 2
def claim_1 : Prop :=
  ∀ (m n : Nat) (Ks Kn : Type) [Field Ks] [Field Kn] [Fintype Ks] [Fintype Kn]
      [DecidableEq Ks] [DecidableEq Kn] [Algebra Ks Kn],
    Fintype.card Ks = 2 ^ m → Fintype.card Kn = (Fintype.card Ks) ^ n →
    ∀ (phi psi : Kn → Kn) (g h : Polynomial Kn),
      (∀ x : Kn, ∃ z : Ks, z ≠ 0 ∧ algebraMap Ks Kn z = Polynomial.eval (psi x) h) →
      ∀ alpha : Kn, alpha ≠ 0 →
        {x : Kn | phi x = 0 ∧ psi x = 0} = {0, alpha} →
        Set.BijOn (fun x : Kn => Polynomial.eval x h * phi x + psi (Polynomial.eval x g)) (Set.range psi) (Set.range psi) →
        isTwoToOne (fun x : Kn => Polynomial.eval (psi x) h * phi x + Polynomial.eval (psi x) g)

end Audit.A3475s12
