import Mathlib

set_option autoImplicit false

namespace Audit.A3138s10

noncomputable def inrad {D : ℕ} (Ω : Set (Fin D → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ y, Metric.ball y r ⊆ Ω}

noncomputable def avgSet {D : ℕ} (S : Set (Fin D → ℤ))
    (f : (Fin D → ℤ) → ℝ) : ℝ :=
  (∑ᶠ x : S, f x.1) / (Nat.card S : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ D : ℕ, ∃ CD : ℝ, 1 < CD ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Ω : Set (Fin D → ℝ)) (f : (Fin D → ℤ) → ℝ),
      IsOpen Ω →
      Bornology.IsBounded Ω →
      Convex ℝ Ω →
      CD < inrad Ω →
      (∀ x, 0 ≤ f x) →
      avgSet ((fun x : Fin D → ℤ => fun i => (x i : ℝ)) ⁻¹' Ω) f ≤
        C * sSup (Set.range (fun y : Fin D → ℝ =>
          avgSet {x : Fin D → ℤ | ∀ i,
            y i - inrad Ω ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ y i + inrad Ω} f))

end Audit.A3138s10
