import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3304s5

noncomputable def lubell_mass (n : ℕ) (F : Finset (Finset (Fin n))) : ℝ :=
  ∑ S ∈ F, (1 : ℝ) / Nat.choose n S.card

noncomputable def r_pivot_count (n : ℕ) (F : Finset (Finset (Fin n)))
    (A : Finset (Fin n)) (r : ℕ) : ℕ :=
  (Finset.filter
    (fun X =>
      ∃ Y ∈ Finset.powersetCard r (Finset.univ \ A),
        ∃ B ∈ F, B = (A \ X) ∪ Y)
    (Finset.powersetCard r A)).card

noncomputable def is_flexible (n : ℕ) (F : Finset (Finset (Fin n)))
    (A : Finset (Fin n)) (r : ℕ) (γ : ℝ) : Prop :=
  A ∈ F ∧
    (r_pivot_count n F A r : ℝ) ≥ (1 - γ) * (Nat.choose A.card r : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ (r n : ℕ) (γ : ℝ), 0 < γ → γ ≤ 1 →
    ∀ (F : Finset (Finset (Fin n))),
      (∀ A ∈ F, ¬is_flexible n F A r γ) →
      (∀ A ∈ F, 2 * A.card ≤ n) →
      lubell_mass n F ≤ (r : ℝ) + 2 * (r : ℝ)^2 * γ⁻¹

end Audit.A3304s5
