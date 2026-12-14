import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s27

structure Code where
  length : ℕ
  dimension : ℕ
  minimumDistance : ℕ
  fieldSize : ℕ
  cyclic : Bool
  distribution : List (ℕ × ℕ)

def claim_1 : Prop :=
  ∀ (p s m N : ℕ) (C : Code),
    p.Prime →
    ∃ s : ℕ, 7 = p ^ s →
    ∃ m : ℕ, m = 3 →
    N = 3 * (7 - 1) →
    C.length = 19 ∧
    C.dimension = 3 ∧
    C.minimumDistance = 15 ∧
    C.fieldSize = 7 ∧
    C.cyclic = true ∧
    C.distribution =
      [(0, 1), (15, 114), (16, 114), (27, 114)]

end Audit.A3443s27
