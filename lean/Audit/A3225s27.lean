import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3225s27

def BoundedGeometrySpace (α : Type) [MetricSpace α] : Prop :=
  ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ x : α,
    (Metric.ball x r).Finite ∧ (Metric.ball x r).ncard ≤ N

def IsExactSpace (α : Type) [MetricSpace α] : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∃ (ι : Type) (U : ι → Set α) (ψ : ι → α → ℝ),
      (∀ x : α, ∃ i : ι, x ∈ U i) ∧
      (∀ i : ι, ∀ x : α, x ∉ U i → ψ i x = 0) ∧
      (∀ i : ι, ∀ x : α, 0 ≤ ψ i x ∧ ψ i x ≤ 1) ∧
      (∀ x : α, ∑' i : ι, ψ i x = 1) ∧
      (∃ B : ℝ, ∀ i : ι, Metric.diam (U i) ≤ B) ∧
      (∀ x y : α, dist x y ≤ R →
        ∑' i : ι, |ψ i x - ψ i y| ≤ ε)

def HasPropertyASpace (α : Type) [MetricSpace α] : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∃ (ι : Type) (U : ι → Set α) (ψ : ι → α → ℝ),
      (∀ x : α, ∃ i : ι, x ∈ U i) ∧
      (∀ i : ι, ∀ x : α, x ∉ U i → ψ i x = 0) ∧
      (∀ i : ι, ∀ x : α, 0 ≤ ψ i x ∧ ψ i x ≤ 1) ∧
      (∀ x : α, ∑' i : ι, ψ i x = 1) ∧
      (∀ x : α, {i : ι | ψ i x ≠ 0}.Finite) ∧
      (∃ B : ℝ, ∀ i : ι, Metric.diam (U i) ≤ B) ∧
      (∀ x y : α, dist x y ≤ R →
        ∑' i : ι, |ψ i x - ψ i y| ≤ ε)

def claim_1 : Prop :=
  ∀ (α : Type) [MetricSpace α],
    (HasPropertyASpace α → IsExactSpace α) ∧
    (BoundedGeometrySpace α → IsExactSpace α → HasPropertyASpace α)

end Audit.A3225s27
