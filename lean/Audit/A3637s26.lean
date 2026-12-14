import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s26

/-- Definition 4.4 from the paper: A metric family X is exact if for every R > 0 and ε > 0,
for every X in the family there is a partition of unity on X subordinate to a cover U_X of X
such that the collection of all covering sets is bounded and the uniform continuity condition holds. -/
def IsExact (ι : Type*) [Countable ι] (X : ι → Type*)
    [∀ i, MetricSpace (X i)] : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) (i : ι),
    ∃ (U : Set (Set (X i))) (ψ : Set (X i) → X i → ℝ),
      (∀ x : X i, ∃ s ∈ U, x ∈ s) ∧
      (∀ s ∈ U, ∀ x, 0 ≤ ψ s x) ∧
      (∀ x : X i, ∑' s : {s : Set (X i) // s ∈ U}, ψ s.val x = 1) ∧
      (∀ s ∈ U, ∀ x, ψ s x ≠ 0 → x ∈ s) ∧
      (∃ D : ℝ, ∀ s ∈ U, ∀ x y, x ∈ s → y ∈ s → dist x y ≤ D) ∧
      (∀ x y : X i, dist x y ≤ R →
        ∑' s : {s : Set (X i) // s ∈ U}, |ψ s.val x - ψ s.val y| ≤ ε)

def claim_1 : Prop :=
  ∀ (ι : Type*) [Countable ι] (X : ι → Type*)
    [hinst : ∀ i, MetricSpace (X i)],
    IsExact ι X ↔
    ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) (i : ι),
      ∃ (U : Set (Set (X i))) (ψ : Set (X i) → X i → ℝ),
        (∀ x : X i, ∃ s ∈ U, x ∈ s) ∧
        (∀ s ∈ U, ∀ x, 0 ≤ ψ s x) ∧
        (∀ x : X i, ∑' s : {s : Set (X i) // s ∈ U}, ψ s.val x = 1) ∧
        (∀ s ∈ U, ∀ x, ψ s x ≠ 0 → x ∈ s) ∧
        (∃ D : ℝ, ∀ s ∈ U, ∀ x y, x ∈ s → y ∈ s → dist x y ≤ D) ∧
        (∀ x y : X i, dist x y ≤ R →
          ∑' s : {s : Set (X i) // s ∈ U}, |ψ s.val x - ψ s.val y| ≤ ε)

end Audit.A3637s26
