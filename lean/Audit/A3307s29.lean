import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s29

open Filter Topology Finset MeasureTheory
noncomputable def normL2R {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  Real.sqrt (∫ x, |f x| ^ 2 ∂μ)
def CompactSys {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X → X) (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, ∃ k ∈ Finset.Icc 1 K, normL2R μ (fun x => f (T^[m] x) - f (T^[k] x)) < ε
def claim_1 : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X), Measurable T → MeasurePreserving T μ μ → ∀ (φ φc φw : X → ℝ), (∀ x : X, φ x = φc x + φw x) → MemLp φ 2 μ → CompactSys μ T φ → CompactSys μ T φc → ∀ a b : ℝ, a ≤ b → (∀ x : X, a ≤ φ x ∧ φ x ≤ b) → ∀ x : X, a ≤ φc x ∧ φc x ≤ b

end Audit.A3307s29
