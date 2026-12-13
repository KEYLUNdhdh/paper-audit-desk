import Mathlib

set_option autoImplicit false

namespace Audit.A2945s5

noncomputable def claim_1 : Prop :=
  ∀ (β : Type) (Ip : β → ℝ) (Tf : β → ℝ) (IsConst : β → Prop),
    ∃ p0 : ℝ, 0 < p0 ∧ ∀ p : ℝ, p ≤ p0 →
      ∃ tp tpp : ℝ, p ^ 3 / 6 < tp ∧ tp < tpp ∧ tpp < 1 / 6 ∧
        (∃ ct : ℝ → β, (∀ t : ℝ, Tf (ct t) = t) ∧
          ((∀ t : ℝ, t ∈ Set.Ioo (p ^ 3 / 6) tp →
            IsConst (ct t) ∧ ∀ g : β, Tf g = t → Ip (ct t) ≤ Ip g) ∧
           (∀ t : ℝ, t ∈ Set.Ioo tpp (1 / 6) →
            IsConst (ct t) ∧ ∀ g : β, Tf g = t → Ip (ct t) ≤ Ip g))) ∧
        (∃ S : Set ℝ, S.Nonempty ∧ S ⊆ Set.Ioo tp tpp ∧
          ∀ t ∈ S, ∀ f : β, Tf f = t →
            (∀ g : β, Tf g = t → Ip f ≤ Ip g) → ¬ IsConst f)

end Audit.A2945s5
