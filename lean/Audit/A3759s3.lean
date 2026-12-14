import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s3

def LocLe {k : Nat} {F : Type*} [Field F] (C : Set (Fin k → F)) (c : Fin k → F) (r : Nat) : Prop :=
  ∃ R : Set (Fin k → F), R ⊆ C ∧ R.Finite ∧ Set.ncard R ≤ r ∧ c ∈ Submodule.span F R
def HasInfoLoc {k : Nat} {F : Type*} [Field F] (C : Set (Fin k → F)) (r : Nat) : Prop :=
  ∃ I : Set (Fin k → F), I ⊆ C ∧ I.Finite ∧ Set.ncard I = k ∧
    Submodule.span F I = ⊤ ∧ (∀ c ∈ I, LocLe C c r)
def claim_1 : Prop :=
  ∀ (k n r : Nat) (F : Type*) [Field F] (C : Set (Fin k → F)),
    (HasInfoLoc C r ↔
      ∃ I : Set (Fin k → F), I ⊆ C ∧ I.Finite ∧ Set.ncard I = k ∧
        Submodule.span F I = ⊤ ∧ (∀ c ∈ I, LocLe C c r)) ∧
    (HasInfoLoc C r →
      ∃ I : Set (Fin k → F), I ⊆ C ∧ I.Finite ∧ Set.ncard I = k ∧
        C.Finite ∧ Set.ncard C = n ∧ Submodule.span F I = ⊤ ∧
        (∀ c ∈ I, LocLe C c r) ∧
        ∃ e : Fin k → (Fin k → F), (∀ i, e i = Pi.single i (1 : F)) ∧ Set.range e = I ∧
          ∀ c ∈ I, ∃ i : Fin k, c = e i)

end Audit.A3759s3
