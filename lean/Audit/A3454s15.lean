import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s15

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] (σ : F ≃+* F)
    (k : ℕ) (hk : 0 < k)
    (m : ℕ)
    (P : Matrix (Fin k) (Fin m) F)
    (α : F) (hα : α ≠ 0),
    let PP := P * (P.map σ).transpose
    (1 + (α * σ α) • PP).det ≠ 0 ↔ (Matrix.charpoly PP).eval (-1 / (α * σ α)) ≠ 0

end Audit.A3454s15
