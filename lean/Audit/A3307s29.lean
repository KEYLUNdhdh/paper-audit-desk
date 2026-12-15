import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s29

open MeasureTheory
open Filter
open scoped Topology

def compactAlongT {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X → X) (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧
    (∫ x, (f (T^[m] x) - f (T^[k] x)) ^ 2 ∂μ) ≤ ε

def folnerNat (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧ ∀ m : ℕ,
    Tendsto (fun N => (((Φ N).image (fun n => n + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun n => n + m))).card / (Φ N).card : ℕ → ℝ) atTop (nhds 0)

def weakMixingAlongT {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X → X) (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ h : X → ℝ, ∀ Φ : ℕ → Finset ℕ, folnerNat Φ →
    Tendsto (fun N => (((Φ N).filter (fun n => ε < |∫ x, f (T^[n] x) * h x ∂μ|)).card : ℝ) / ((Φ N).card : ℝ)) atTop (nhds 0)

def claim_1 : Prop :=
  ∀ (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    (μ : Measure X) (T : X → X) (φ φc φw : X → ℝ) (a b : ℝ),
    IsProbabilityMeasure μ → Measurable T → MeasureTheory.MeasurePreserving T μ μ →
    MemLp φ 2 μ → MemLp φc 2 μ → MemLp φw 2 μ →
    (∀ x : X, φ x = φc x + φw x) → compactAlongT μ T φc → weakMixingAlongT μ T φw →
    a ≤ b → (∀ x : X, a ≤ φ x ∧ φ x ≤ b) →
    ∀ x : X, a ≤ φc x ∧ φc x ≤ b

end Audit.A3307s29
