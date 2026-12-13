import Mathlib

set_option autoImplicit false

namespace Audit.A2541s22

def avgOf (f : Fin 1000000 → ℚ) : ℚ :=
  (∑ i : Fin 1000000, f i) / (1000000 : ℚ)

def claim_1 : Prop :=
  ∃ sizeCube : Fin 1000000 → ℕ,
  ∃ cubeSeconds : Fin 1000000 → ℚ,
  ∃ conquerSeconds : Fin 1000000 → ℚ,
  ∃ valSeconds : Fin 1000000 → ℚ,
    (∃ i, sizeCube i = 12) ∧
    (∃ i, sizeCube i = 49) ∧
    (∀ i, 12 ≤ sizeCube i ∧ sizeCube i ≤ 49) ∧
    avgOf cubeSeconds = 7887 / 100 ∧
    avgOf conquerSeconds = 4752 / 100 ∧
    avgOf valSeconds = 6062 / 100

end Audit.A2541s22
