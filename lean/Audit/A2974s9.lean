import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s9

def fam2 : Finset (Finset ℕ) := {∅, {1}, {2}, {1, 2}}

def claim_1 : Prop :=
  ∃ (m : ℕ) (F : Finset (Finset ℕ)),
    m ≥ 2 ∧
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧
    F.sup id = {1, 2} ∧
    ∃ i : ℕ, ∃ A ∈ F, ∃ B ∈ F, A.erase i = B.erase i ∧ A ≠ B

end Audit.A2974s9
