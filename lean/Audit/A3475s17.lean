import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s17

def cDeltaLe {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : K → K) (c : K) (bound : Nat) : Prop :=
  ∀ a b : K, (Finset.univ.filter (fun x : K => F (x + a) - c * F x = b)).card ≤ bound
def claim_1 : Prop :=
  ∀ (p m n : Nat) (Ks Kn : Type) [Field Ks] [Field Kn] [Fintype Ks] [Fintype Kn]
      [DecidableEq Ks] [DecidableEq Kn] [Algebra Ks Kn],
    Nat.Prime p → Fintype.card Ks = p ^ m → Fintype.card Kn = (Fintype.card Ks) ^ n →
    ∀ (u : Ks) (c : Ks) (phi : Kn → Kn) (g : Polynomial Kn)
        (t : Nat) (d : Nat → Nat),
      u ≠ 0 → c ≠ 1 →
      (∀ i : Nat, i < t → 1 ≤ d i ∧ d i ≤ Fintype.card Ks - 1 ∧ d i ∣ Fintype.card Ks - 1) →
      let J : Set Kn := Set.range (fun x : Kn => x ^ (Fintype.card Ks) - x)
      let F : Kn → Kn := fun x : Kn => algebraMap Ks Kn u * phi x +
        ∑ i ∈ Finset.range t, (Polynomial.eval (x ^ (Fintype.card Ks) - x) g) ^ ((Fintype.card Kn - 1) / d i)
      ((cDeltaLe F (algebraMap Ks Kn c) 1) ↔
        ({x : Kn | phi x = 0 ∧ ∃ y : Ks, algebraMap Ks Kn y = x} = {0} ∧ Set.BijOn phi J J)) ∧
      (Fintype.card Ks = 2 ^ m → Set.BijOn phi J J →
        (∀ y : Ks, (Finset.univ.filter (fun x : Ks => phi (algebraMap Ks Kn x) = algebraMap Ks Kn y)).card = 2) →
        cDeltaLe F (algebraMap Ks Kn c) 2)

end Audit.A3475s17
