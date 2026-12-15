import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2861s4

def claim_1 : Prop :=
  ∀ (ℓ : Nat) (r : Nat) (C : Fin r → Set Nat),
    (∀ n : Nat, (∃ i : Fin r, n ∈ C i)) →
    ∃ i : Fin r, ∃ a d : Nat, ∀ j : Fin ℓ,
      a + j.val * d ∈ C i

end Audit.A2861s4
