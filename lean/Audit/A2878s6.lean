import Mathlib

set_option autoImplicit false

namespace Audit.A2878s6

def multipartiteEdges {p : ℕ} (a : Fin p → ℕ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, if i < j then (a i : ℝ) * (a j : ℝ) else 0

noncomputable def turanEdges (n p : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ a : Fin p → ℕ, (∑ i, a i) = n ∧ x = multipartiteEdges a}

def claim_1 : Prop :=
  ∀ (n p : ℕ) (t : ℝ) (a : Fin p → ℕ),
    1 ≤ n →
    1 ≤ p →
    0 ≤ t →
    (∑ i, a i) = n →
    turanEdges n p - 2 * t ≤ multipartiteEdges a →
    (∑ i, ((a i : ℝ) - (n : ℝ) / (p : ℝ)) ^ 2) ≤ 4 * t

end Audit.A2878s6
