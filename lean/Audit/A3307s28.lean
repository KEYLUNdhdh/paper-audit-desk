import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s28

noncomputable def l2Norm {X : Type} [MeasurableSpace X] (μ : MeasureTheory.Measure X) (f : X → ℂ) : ℝ :=
  Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)

def IsCompactShift {X : Type} [MeasurableSpace X] (μ : MeasureTheory.Measure X) (T : X → X) (f : X → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧
    l2Norm μ (fun x => f (T^[m] x) - f (T^[k] x)) ≤ ε

def IsRealValued {X : Type} (f : X → ℂ) : Prop :=
  ∀ x, (f x).im = 0

noncomputable def absFun {X : Type} (f : X → ℂ) : X → ℂ :=
  fun x => ((‖f x‖ : ℝ) : ℂ)

def minFun {X : Type} (f g : X → ℂ) : X → ℂ :=
  fun x => ((min (f x).re (g x).re : ℝ) : ℂ)

def maxFun {X : Type} (f g : X → ℂ) : X → ℂ :=
  fun x => ((max (f x).re (g x).re : ℝ) : ℂ)

def claim_1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    (T : X → X),
    Measurable T → MeasureTheory.MeasurePreserving T μ μ →
    (∀ c : ℂ, IsCompactShift μ T (fun _ : X => c)) ∧
    (∀ φ : X → ℂ, MeasureTheory.MemLp φ 2 μ → IsCompactShift μ T φ →
      IsCompactShift μ T (absFun φ)) ∧
    (∀ φ ψ : X → ℂ, MeasureTheory.MemLp φ 2 μ → MeasureTheory.MemLp ψ 2 μ →
      IsRealValued φ → IsRealValued ψ →
      IsCompactShift μ T φ → IsCompactShift μ T ψ →
      IsCompactShift μ T (minFun φ ψ) ∧ IsCompactShift μ T (maxFun φ ψ))

end Audit.A3307s28
