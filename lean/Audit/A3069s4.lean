import Mathlib

set_option autoImplicit false

namespace Audit.A3069s4

noncomputable def finMI {X Y : Type} [Fintype X] [Fintype Y] (p : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, p x y * Real.logb 2 (p x y / ((∑ y', p x y') * (∑ x', p x' y)))
noncomputable def isDist {X : Type} [Fintype X] (μ : X → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1
noncomputable def claim_1 : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y]
    (μ μ₁ μ₂ : X → ℝ) (ν ν₁ ν₂ : X → Y → ℝ),
    isDist μ → isDist μ₁ → isDist μ₂ →
    (∀ x, isDist (ν x)) → (∀ x, isDist (ν₁ x)) → (∀ x, isDist (ν₂ x)) →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) * finMI (fun x y => μ₁ x * ν x y) + t * finMI (fun x y => μ₂ x * ν x y) ≤
        finMI (fun x y => ((1 - t) * μ₁ x + t * μ₂ x) * ν x y) ∧
      finMI (fun x y => μ x * ((1 - t) * ν₁ x y + t * ν₂ x y)) ≤
        (1 - t) * finMI (fun x y => μ x * ν₁ x y) + t * finMI (fun x y => μ x * ν₂ x y)

end Audit.A3069s4
