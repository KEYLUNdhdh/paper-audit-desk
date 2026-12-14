import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s10

def inn {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i, x i * y i
def claim_1 : Prop :=
  ∀ (a : ℝ) (d N : ℕ) (v : Fin N → Fin d → ℝ) (G : SimpleGraph (Fin N)),
    0 < a → a < 1 →
    (∀ i, inn (v i) (v i) = 1) →
    (∀ i j, i ≠ j → inn (v i) (v j) = a ∨ inn (v i) (v j) = -a) →
    (∀ i j, i ≠ j → (G.Adj i j ↔ inn (v i) (v j) = -a)) →
    ∀ s : Finset (Fin N), G.IsClique (s : Set (Fin N)) →
      (s.card : ℝ) ≤ a⁻¹ + 1

end Audit.A3522s10
