import Mathlib

set_option autoImplicit false

namespace Audit.A3307s28

def compactFunAux {X : Type} [MeasurableSpace X] (μ : MeasureTheory.Measure X) (T : X → X) (f : X → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ Real.sqrt (∫ x, ‖f (T^[m] x) - f (T^[k] x)‖ ^ 2 ∂μ) ≤ ε

def claim_1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ] (T : X → X),
    Measurable T → MeasureTheory.MeasurePreserving T μ μ →
    (∀ c : ℂ, compactFunAux μ T (fun _ => c)) ∧
    (∀ φ : X → ℂ, MeasureTheory.MemLp φ 2 μ → compactFunAux μ T φ →
      compactFunAux μ T (fun x => (‖φ x‖ : ℂ))) ∧
    (∀ φ ψ : X → ℂ, MeasureTheory.MemLp φ 2 μ → MeasureTheory.MemLp ψ 2 μ →
      (∀ x, (φ x).im = 0) → (∀ x, (ψ x).im = 0) →
      compactFunAux μ T φ → compactFunAux μ T ψ →
      compactFunAux μ T (fun x => ((min (φ x).re (ψ x).re : ℝ) : ℂ)) ∧
      compactFunAux μ T (fun x => ((max (φ x).re (ψ x).re : ℝ) : ℂ)))

end Audit.A3307s28
