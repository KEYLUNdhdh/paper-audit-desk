import Mathlib

set_option autoImplicit false

namespace Audit.A2708s9

noncomputable def compSize {n : Nat} (G : SimpleGraph (Fin n)) (v : Fin n) : Nat :=
  Set.ncard {u | G.Reachable v u}
noncomputable def L1 {n : Nat} (G : SimpleGraph (Fin n)) : Nat :=
  Finset.univ.sup fun v => compSize G v
def claim_1 : Prop :=
  (∀ (n : Nat) (G H : SimpleGraph (Fin n)), G ≤ H → L1 G ≤ L1 H) ∧
  (∀ (n : Nat) (G : Nat → SimpleGraph (Fin n)) (β : Real) (m Δ j : Nat),
    (∀ t, G t ≤ G (t + 1)) → 1 ≤ j → j ≤ Δ →
    (L1 (G (m + Δ)) : Real) ≤ β * (n : Real) →
    (L1 (G (m + j - 1)) : Real) ≤ β * (n : Real))

end Audit.A2708s9
