import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2878s14

def crossEdges {m : Nat} (a : Fin m → Nat) : Nat :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then a i * a j else 0
noncomputable def turanEdges (n p : Nat) : Nat :=
  sSup {e | ∃ a : Fin p → Nat, (∑ i, a i) = n ∧ e = crossEdges a}
def claim_1 : Prop :=
  ∀ (n p s : Nat), 1 ≤ n → 1 ≤ p → s ≤ p →
    ∀ a : Fin s → Nat, (∑ i, a i) = n → (∀ i, 1 ≤ a i) →
    (∑ i : Fin s, a i * (∑ j : Fin s, if i < j then a j else 0)) = crossEdges a ∧
    crossEdges a ≤ turanEdges n p

end Audit.A2878s14
