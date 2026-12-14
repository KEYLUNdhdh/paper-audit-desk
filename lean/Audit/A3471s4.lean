import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s4

abbrev Label : Type := { y : ℝ // y = 1 ∨ y = -1 }

noncomputable def Cnd (φ : ℝ → ℝ) (η α : ℝ) : ℝ := η * φ α + (1 - η) * φ (-α)

noncomputable def Hfun (φ : ℝ → ℝ) (η : ℝ) : ℝ := ⨅ α : ℝ, Cnd φ η α

noncomputable def Hminus (φ : ℝ → ℝ) (η : ℝ) : ℝ :=
  ⨅ α : { α : ℝ // α * (2 * η - 1) ≤ 0 }, Cnd φ η α.1

def Calibrated (φ : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, η ≠ 1 / 2 → η ∈ Set.Icc 0 1 → Hfun φ η < Hminus φ η

noncomputable def TildePsi (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Hminus φ ((1 + θ) / 2) - Hfun φ ((1 + θ) / 2)

noncomputable def PsiStar (φ : ℝ → ℝ) (v : ℝ) : ℝ :=
  ⨆ θ : ℝ, θ * v - TildePsi φ θ

noncomputable def Psi (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ⨆ v : ℝ, θ * v - PsiStar φ v

noncomputable def Rnat {d : ℕ} (μ : MeasureTheory.ProbabilityMeasure ((Fin d → ℝ) × Label))
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ((μ : MeasureTheory.Measure ((Fin d → ℝ) × Label))
    { p | f p.1 * p.2.1 ≤ 0 }).toReal

noncomputable def RnatStar {d : ℕ} (μ : MeasureTheory.ProbabilityMeasure ((Fin d → ℝ) × Label)) : ℝ :=
  ⨅ f : (Fin d → ℝ) → ℝ, Rnat μ f

noncomputable def Radv {d : ℕ} (μ : MeasureTheory.ProbabilityMeasure ((Fin d → ℝ) × Label))
    (f : (Fin d → ℝ) → ℝ) (ε : ℝ) : ℝ :=
  ((μ : MeasureTheory.Measure ((Fin d → ℝ) × Label))
    { p | ∃ x' : Fin d → ℝ, ‖x' - p.1‖ ≤ ε ∧ f x' * p.2.1 ≤ 0 }).toReal

noncomputable def Rphi {d : ℕ} (μ : MeasureTheory.ProbabilityMeasure ((Fin d → ℝ) × Label))
    (φ : ℝ → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ p, φ (f p.1 * p.2.1) ∂(μ : MeasureTheory.Measure ((Fin d → ℝ) × Label))

noncomputable def RphiStar {d : ℕ} (μ : MeasureTheory.ProbabilityMeasure ((Fin d → ℝ) × Label))
    (φ : ℝ → ℝ) : ℝ :=
  ⨅ f : (Fin d → ℝ) → ℝ, Rphi μ φ f

noncomputable def BoundaryExpect {d : ℕ}
    (μ : MeasureTheory.ProbabilityMeasure ((Fin d → ℝ) × Label))
    (f : (Fin d → ℝ) → ℝ) (ε : ℝ) (φ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ p, ⨆ x' : { x' : Fin d → ℝ // ‖x' - p.1‖ ≤ ε }, φ (f x'.1 * f p.1 / lam)
    ∂(μ : MeasureTheory.Measure ((Fin d → ℝ) × Label))

def claim_1 : Prop :=
  ∀ (d : ℕ) (ε : ℝ) (φ : ℝ → ℝ),
    0 ≤ ε →
    2 ≤ Nat.card (Fin d → ℝ) →
    Calibrated φ →
    (∀ η : ℝ, η ∈ Set.Icc 0 1 → ∀ α : ℝ, α * (2 * η - 1) ≤ 0 → Hfun φ η ≤ Cnd φ η α) →
    (∀ x : ℝ, 0 ≤ φ x) →
    Filter.Tendsto φ Filter.atTop (nhds 0) →
    ∀ ξ : ℝ, 0 < ξ →
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    ∃ (μ : MeasureTheory.ProbabilityMeasure ((Fin d → ℝ) × Label))
      (f : (Fin d → ℝ) → ℝ) (lam : ℝ),
      0 < lam ∧
      Radv μ f ε - RnatStar μ = θ ∧
      Psi φ (θ - BoundaryExpect μ f ε φ lam) ≤ Rphi μ φ f - RphiStar μ φ ∧
      Rphi μ φ f - RphiStar μ φ ≤
        Psi φ (θ - BoundaryExpect μ f ε φ lam) + ξ

end Audit.A3471s4
