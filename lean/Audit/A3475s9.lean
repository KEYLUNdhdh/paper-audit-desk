import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s9

def cDeltaLe {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : K → K) (c : K) (bound : Nat) : Prop :=
  ∀ a b : K, (Finset.univ.filter (fun x : K => F (x + a) - c * F x = b)).card ≤ bound
def claim_1 : Prop :=
  ∀ (p m : Nat) (Ks Kn : Type) [Field Ks] [Field Kn] [Fintype Ks] [Fintype Kn]
      [DecidableEq Ks] [DecidableEq Kn] [Algebra Ks Kn],
    Nat.Prime p → Fintype.card Ks = p ^ m → Fintype.card Kn = (Fintype.card Ks) ^ 2 →
    ∀ (a0 a1 : Kn), a1 ≠ a0 ^ (Fintype.card Ks) →
    ∀ c : Ks, c ≠ 1 →
      cDeltaLe (fun x : Kn => x ^ (Fintype.card Ks + 1) + a0 * x ^ (Fintype.card Ks) + a1 * x)
        (algebraMap Ks Kn c) 2

end Audit.A3475s9
