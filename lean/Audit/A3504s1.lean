import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s1

noncomputable def condPr1 (p : Fin 2 → Fin 2 → Fin 2 → ℝ) (a y : Fin 2) : ℝ :=
  p 1 a y / (p 0 a y + p 1 a y)

noncomputable def gamma (p : Fin 2 → Fin 2 → Fin 2 → ℝ) (a : Fin 2) : ℝ × ℝ :=
  (condPr1 p a 0, condPr1 p a 1)

def eqOdds (p : Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop :=
  condPr1 p 0 0 = condPr1 p 1 0 ∧ condPr1 p 0 1 = condPr1 p 1 1

def eqOpp (p : Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop :=
  condPr1 p 0 1 = condPr1 p 1 1

def claim_1 : Prop :=
  ∀ (p : Fin 2 → Fin 2 → Fin 2 → ℝ),
    (eqOdds p ↔ gamma p 0 = gamma p 1) ∧
    (eqOpp p ↔ (gamma p 0).2 = (gamma p 1).2)

end Audit.A3504s1
