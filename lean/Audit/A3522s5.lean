import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s5

open Classical in
def claim_1 : Prop :=
  ∀ (α : ℝ) (d N : ℕ), 0 < α → α < 1 →
    ((∃ v : Fin N → EuclideanSpace ℝ (Fin d),
        (∀ i, ‖v i‖ = 1) ∧
          ∀ i j, i ≠ j →
            inner ℝ (v i) (v j) = α ∨ inner ℝ (v i) (v j) = -α) ↔
      (∃ G : SimpleGraph (Fin N),
        (((1 - α) / (2 * α)) • (1 : Matrix (Fin N) (Fin N) ℝ) -
              G.adjMatrix ℝ +
              (1 / 2 : ℝ) • Matrix.of (fun _ _ => (1 : ℝ))).PosSemidef ∧
        Matrix.rank
          (((1 - α) / (2 * α)) • (1 : Matrix (Fin N) (Fin N) ℝ) -
              G.adjMatrix ℝ +
              (1 / 2 : ℝ) • Matrix.of (fun _ _ => (1 : ℝ))) ≤ d))

end Audit.A3522s5
