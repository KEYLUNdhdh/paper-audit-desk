import Mathlib

set_option autoImplicit false

namespace Audit.A2945s3

noncomputable def claim_1 : Prop :=
  ∀ (α : Type) [TopologicalSpace α] [PseudoMetricSpace α]
    (Ip : α → ℝ) (Tf : α → ℝ) (φ : ℝ → ℝ → ℝ)
    (ProbT : ℕ → ℝ → ℝ → ℝ) (ProbCond : ℕ → ℝ → ℝ → ℝ),
    ((∀ p : ℝ, 0 < p → p < 1 → ∀ t : ℝ, 0 ≤ t →
      Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ) ^ 2) * Real.log (ProbT n p t))
        Filter.atTop (nhds (-φ p t))) ∧
    (∀ p : ℝ, 0 < p → p < 1 → ∀ t : ℝ, p ^ 3 / 6 < t → t < 1 / 6 →
      ∃ Fptstar : Set α, ∃ Ftildeptstar : Set α,
        Ftildeptstar.Nonempty ∧ IsCompact Ftildeptstar ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ C = C ∧
          ∀ n : ℕ, ProbCond n ε t ≤ Real.exp (-C * (n : ℝ) ^ 2))))

end Audit.A2945s3
