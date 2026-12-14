import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s4

def claim_1 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
    (M.transpose = M) →
    (∀ i : Fin n, ∑ j : Fin n, M i j = 1) →
    (∀ j : Fin n, ∑ i : Fin n, M i j = 1) →
    (∀ i j : Fin n, 0 ≤ M i j) →
    (∀ x : ℝ, M.charpoly.eval x = 0 → (x = 1 ∨ x = -1)) →
    ∃ (σ : Equiv.Perm (Fin n)), ∀ i j : Fin n, M i j = if σ i = j then (1 : ℝ) else 0

end Audit.A3528s4
