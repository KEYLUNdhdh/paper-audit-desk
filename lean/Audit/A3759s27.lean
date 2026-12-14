import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s27

def LocLe {k : Nat} {F : Type*} [Field F] (C : Set (Fin k → F)) (c : Fin k → F) (r : Nat) : Prop :=
  ∃ R : Set (Fin k → F), R ⊆ C ∧ R.Finite ∧ Set.ncard R ≤ r ∧ c ∈ Submodule.span F R
def claim_1 : Prop :=
  ∀ (k h : Nat) (F : Type*) [Field F] (E : Fin k → Fin h → Prop)
    (cvec : Fin h → Fin k → F) (C : Set (Fin k → F)) (j : Fin h),
    (∀ jj : Fin h, {i : Fin k | cvec jj i ≠ 0} = {i : Fin k | E i jj}) →
    LocLe C (cvec j) (Set.ncard {i : Fin k | cvec j i ≠ 0}) ∧
    Set.ncard {i : Fin k | cvec j i ≠ 0} = Set.ncard {i : Fin k | E i j}

end Audit.A3759s27
