import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s3

def inn {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i, x i * y i
def claim_1 : Prop :=
  ∀ (a : ℝ), 0 < a → a < 1 →
    ∃ Δ : ℕ,
      ∀ (d N : ℕ) (v : Fin N → Fin d → ℝ),
        (∀ i, inn (v i) (v i) = 1) →
        (∀ i j, i ≠ j → inn (v i) (v j) = a ∨ inn (v i) (v j) = -a) →
        ∃ s : Fin N → ℝ,
          (∀ i, s i = 1 ∨ s i = -1) ∧
          ∀ i, (Finset.univ.filter (fun j => j ≠ i ∧
            inn ((s i) • v i) ((s j) • v j) = -a)).card ≤ Δ

end Audit.A3522s3
