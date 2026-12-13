import Mathlib

set_option autoImplicit false

namespace Audit.A2706s11

def claim_1 : Prop :=
  ∀ (q n : Nat) (hqn : 1 < q),
    ∃ (G : Type) (inst : Group G) (g : G),
      orderOf g = q ^ n - 1 ∧
      ∃ (e : Fin (q ^ n - 1) ≃ G),
        ∀ i : Fin (q ^ n - 1),
          e i = g ^ (i : Nat)

end Audit.A2706s11
