import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s11

def CX {n : ℕ} (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) : Set (Fin n) :=
  {v | v ∉ X ∧ (∀ a, a ∈ Y → G.Adj v a) ∧ (∀ b, b ∈ X → b ∉ Y → ¬ G.Adj v b)}
def claim_1 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    ∃ M₁ M₂ : ℕ, 0 < M₁ ∧ 0 < M₂ ∧
      ∀ (n d : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)) (G : SimpleGraph (Fin n)),
        (∀ i, ‖v i‖ = 1) →
        (∀ i j, i ≠ j → @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (v i) (v j) = α ∨ @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (v i) (v j) = -α) →
        (∀ i j, G.Adj i j ↔ @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (v i) (v j) = -α) →
        ∀ X : Finset (Fin n),
          (∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b) →
          M₁ ≤ X.card →
          (∀ x ∈ CX G X ∅, Nat.card {w // w ∈ CX G X ∅ ∧ G.Adj x w} ≤ Nat.ceil (((1 - α) / (2 * α)) ^ 2)) ∧
          (∀ Y : Finset (Fin n), Y ⊆ X → Y.Nonempty → Y ≠ X → Nat.card ↥(CX G X Y) ≤ M₂)

end Audit.A3522s11
