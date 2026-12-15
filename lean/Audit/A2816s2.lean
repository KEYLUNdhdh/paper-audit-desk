import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2816s2

def ProperlyConvexOpen2 {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))), ProperlyConvexOpen2 Ω →
  ∀ (R : ℝ), 0 < R →
  (∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ R) →
  (∀ r : ℝ, r < R → ∃ x ∈ Ω, ∃ y ∈ Ω, r < dist x y) →
  ∀ (dΩ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  (∀ x ∈ Ω, ∀ y ∈ Ω, 0 ≤ dΩ x y) →
  ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ (R / 2) * dΩ x y

end Audit.A2816s2
