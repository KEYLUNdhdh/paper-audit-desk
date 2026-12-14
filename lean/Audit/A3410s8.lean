import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s8

def Word (w : List ℕ) : Prop :=
  ∀ a ∈ w, a ≤ 2

def SequentialPeriodWellDefined (w : List ℕ) : Prop :=
  w.head? = some 2 ∧ w.getLast? = some 2

def claim_1 : Prop :=
  ∀ w : List ℕ,
    Word w →
    w ≠ [] →
      (SequentialPeriodWellDefined w ↔
        (w.head? = some 2 ∧ w.getLast? = some 2))

end Audit.A3410s8
