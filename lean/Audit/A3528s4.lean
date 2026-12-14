import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s4

def claim_1 : Prop :=
  ∀ n : Nat, ∀ M : Matrix (Fin n) (Fin n) ℝ,
    M = Matrix.transpose M →
    (∀ i : Fin n, (∑ j : Fin n, M i j = (1 : ℝ)) ∧ (∑ j : Fin n, M j i = (1 : ℝ))) →
    (∀ i j : Fin n, (0 : ℝ) ≤ M i j) →
    M * M = (1 : Matrix (Fin n) (Fin n) ℝ) →
    ∃ f : Fin n ≃ Fin n, ∀ i j : Fin n, M i j = if j = f i then (1 : ℝ) else (0 : ℝ)

end Audit.A3528s4
