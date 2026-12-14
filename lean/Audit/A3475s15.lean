import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s15

def cDeltaLe {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : K → K) (c : K) (bound : Nat) : Prop :=
  ∀ a b : K, (Finset.univ.filter (fun x : K => F (x + a) - c * F x = b)).card ≤ bound
def claim_1 : Prop :=
  ∀ (p m n : Nat) (Ks Kn : Type) [Field Ks] [Field Kn] [Fintype Ks] [Fintype Kn]
      [DecidableEq Ks] [DecidableEq Kn] [Algebra Ks Kn],
    Nat.Prime p → Fintype.card Ks = p ^ m → Fintype.card Kn = (Fintype.card Ks) ^ n →
    p ∣ n →
    ∀ (u : Ks) (c : Ks) (phi : Kn → Kn) (g : Polynomial Kn) (Tr : Kn → Ks),
      u ≠ 0 → c ≠ 1 → phi 1 ≠ 0 →
      (∀ z : Ks, ∃ w : Ks, Polynomial.eval (algebraMap Ks Kn z) g = algebraMap Ks Kn w) →
      ((cDeltaLe (fun x : Kn => algebraMap Ks Kn u * phi x +
          Polynomial.eval (algebraMap Ks Kn (Tr x)) g) (algebraMap Ks Kn c) 1) ↔
        ({x : Kn | phi x = 0 ∧ Tr x = 0} = {0}))

end Audit.A3475s15
