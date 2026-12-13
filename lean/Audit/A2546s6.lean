import Mathlib

set_option autoImplicit false

namespace Audit.A2546s6

def canPartitionInto (d n : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin d)),
    Metric.diam S = 1 →
    ∃ T : Fin n → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i, Metric.diam (T i) < 1) ∧
      (∀ i, T i ⊆ S) ∧
      (∀ x ∈ S, ∃ i, x ∈ T i) ∧
      ∀ i j, i ≠ j → Disjoint (T i) (T j)

noncomputable def borsukNumber (d : ℕ) : ℕ :=
  sInf {n | canPartitionInto d n}

def claim_1 : Prop :=
  ∀ d : ℕ, 0 < d → d + 1 ≤ borsukNumber d

end Audit.A2546s6
