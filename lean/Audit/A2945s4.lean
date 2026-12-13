import Mathlib

set_option autoImplicit false

namespace Audit.A2945s4

noncomputable def claim_1 : Prop :=
  ∀ (β : Type) (p : ℝ) (_hp0 : 0 < p) (_hp1 : p < 1)
    (Ip : β → ℝ) (Tf : β → ℝ) (φ : ℝ → ℝ → ℝ) (Fptstar : ℝ → Set β),
    (ContinuousOn (fun t : ℝ => φ p t) (Set.Ico 0 (1 / 6))) ∧
    ((∀ t : ℝ, t ∈ Set.Ico 0 (p ^ 3 / 6) → φ p t = 0) ∧
      StrictMonoOn (fun t : ℝ => φ p t) (Set.Ioo (p ^ 3 / 6) (1 / 6)) ∧
      (∀ t s : ℝ, p ^ 3 / 6 < t → t < s → s < 1 / 6 →
        φ p t < (t / s) ^ ((1 : ℝ) / 3) * φ p s)) ∧
    (∀ t : ℝ, p ^ 3 / 6 < t → t < 1 / 6 →
      (φ p t = sInf (Ip '' {f | Tf f = t})) ∧
      (∀ fn : ℕ → β, (∀ n : ℕ, t ≤ Tf (fn n)) →
        Filter.Tendsto (fun n : ℕ => Ip (fn n)) Filter.atTop (nhds (φ p t)) →
        Filter.Tendsto (fun n : ℕ => Tf (fn n)) Filter.atTop (nhds t)) ∧
      (∀ f ∈ Fptstar t, Tf f = t))

end Audit.A2945s4
