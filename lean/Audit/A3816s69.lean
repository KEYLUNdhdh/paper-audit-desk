import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s69

def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, A i j = A j i) →
    let S : Fin n → Fin n → Fin n → Fin n → ℝ :=
      fun i j k l => if i = k ∧ j = l then A i j else 0
    ((∃ (r : ℕ) (w : Fin n → Fin r → ℝ),
        ∀ i j k l, S i j k l = ∑ p, w i p * w j p * w k p * w l p)
    ↔
    (∃ (r : ℕ) (B : Matrix (Fin n) (Fin r) ℝ),
        (∀ i p, 0 ≤ B i p) ∧ A = B * B.transpose))

end Audit.A3816s69
