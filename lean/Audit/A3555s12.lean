import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s12

def ray_hits_segment (q v p₁ p₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ t s : ℝ, 0 ≤ t ∧ 0 ≤ s ∧ s ≤ 1 ∧ q + t • v = (1 - s) • p₁ + s • p₂

def claim_1 : Prop :=
  ∀ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))), P.card = n →
  ∃ q : EuclideanSpace ℝ (Fin 2),
  ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
  (({x : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) |
      x.1 ∈ (P : Set _) ∧ x.2 ∈ (P : Set _) ∧
      x.1 ≠ x.2 ∧ ray_hits_segment q v x.1 x.2}).ncard : ℝ) ≥
    (n : ℝ) * (n : ℝ) / 9

end Audit.A3555s12
