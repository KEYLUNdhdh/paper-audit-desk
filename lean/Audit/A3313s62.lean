import Mathlib

set_option autoImplicit false

namespace Audit.A3313s62

def claim_1 : Prop :=
  ∀ (α : Type) (Neg Pos Line Lap SignlessLap : α → α) (Bipartite : α → Prop) (MaxDegree : α → ℕ) (G : α),
    Line (Neg G) = Neg (Line G) ∧
    (Line (Pos G) = Pos (Line G) → Bipartite G ∧ MaxDegree G ≤ 2) ∧
    Lap (Line (Neg G)) = SignlessLap (Line G)

end Audit.A3313s62
