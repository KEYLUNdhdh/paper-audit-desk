import Mathlib

set_option autoImplicit false

namespace Audit.A3110s6

def claim_1 : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 →
    ∃! B : Matrix (Fin n) (Fin n) ℚ,
      ((A.map (fun x => (x : ℚ))) * B =
        B * (A.map (fun x => (x : ℚ))) ∧
      (A.map (fun x => (x : ℚ))) * B =
        ((A.det : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ))) ∧
      ∀ i j, ∃ z : ℤ, B i j = (z : ℚ)

end Audit.A3110s6
