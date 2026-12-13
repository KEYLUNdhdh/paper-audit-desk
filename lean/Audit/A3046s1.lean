import Mathlib

set_option autoImplicit false

namespace Audit.A3046s1

def claim_1 : Prop :=
  ∀ n : Nat, 6 ≤ n →
    let Dstar : Nat := n / 2 - 1
    (¬ (Odd Dstar ∧ Odd n) →
      ∃ G : SimpleGraph (Fin n), (¬ G.Preconnected) ∧ ∀ v, Nat.card (G.neighborSet v) = Dstar) ∧
    ((Odd Dstar ∧ Odd n) →
      ∃ G : SimpleGraph (Fin n), (¬ G.Preconnected) ∧ ∀ v, Nat.card (G.neighborSet v) = Dstar - 1)

end Audit.A3046s1
