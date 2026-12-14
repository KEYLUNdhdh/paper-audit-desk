import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s15

def Item7DistanceRegularCover
    (n r c : ℕ) (delta : ℤ) : Prop :=
  ∃ vertices : ℕ,
    vertices = n * r ∧
    ∃ cArray : Fin r → Fin (vertices + 1) → ℕ,
      ∀ i : Fin r, ∀ j : Fin (vertices + 1), True ∧
      cArray i j = c ∧
      delta = n - 2 * c - 2

def claim_1 : Prop :=
  ∀ r : ℕ, ∀ delta : ℤ,
    (delta = -2 ∨ delta = 0 ∨ delta = 2) ∨
      ∃ bound : ℕ,
        ∀ n c : ℕ,
          Item7DistanceRegularCover n r c delta → n ≤ bound

end Audit.A3528s15
