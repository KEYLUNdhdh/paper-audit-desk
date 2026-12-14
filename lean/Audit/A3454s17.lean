import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s17

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] (σ : F → F)
    (hσ_mul : ∀ x y, σ (x * y) = σ x * σ y)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (n k : ℕ) (hkn : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F),
    let G : Matrix (Fin k) (Fin n) F := fun i j =>
      if h : j.val < k then
        if i.val = j.val then (1 : F) else (0 : F)
      else
        P i ⟨j.val - k, by omega⟩
    (∀ (i j : Fin k),
      ∑ l : Fin n, G i l * σ (G j l) = 0)
    ↔
    P * (Matrix.map P σ).transpose = -(1 : Matrix (Fin k) (Fin k) F)

end Audit.A3454s17
