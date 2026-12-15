import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s4

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] (n k : ℕ) (hk : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F) (α : F) (hα : α ≠ 0),
    let PPt := P * P.transpose
    let GαGαt := (1 : Matrix (Fin k) (Fin k) F) + (α^2 : F) • PPt
    IsUnit GαGαt ↔ (Matrix.charpoly PPt).eval (-(α^2 : F)⁻¹) ≠ 0

end Audit.A3454s4
