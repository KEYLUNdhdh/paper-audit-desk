import Mathlib

set_option autoImplicit false

namespace Audit.A3039s2

open Filter Topology

noncomputable def euclNorm {k : ℕ} (y : Fin k → ℝ) : ℝ :=
  Real.sqrt (∑ j, (y j) ^ 2)

def PolyGrowth {k : ℕ} (f : (Fin k → ℝ) → ℝ) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ y : Fin k → ℝ, |f y| ≤ C * (1 + (euclNorm y) ^ p)

def WConv {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (X : Ω → Fin k → ℝ) (x : ∀ n : ℕ, Fin k → Fin n → ℝ) : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∀ f : (Fin k → ℝ) → ℝ, Continuous f → PolyGrowth f p →
    Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f (fun j => x n j i))
      Filter.atTop (𝓝 (∫ ω, f (X ω) ∂μ))

def claim_1 : Prop :=
  ∀ {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {S : Type*} [Fintype S] [DecidableEq S]
    (X : Ω → Fin k → ℝ) (x : ∀ n : ℕ, Fin k → Fin n → ℝ)
    (q : S → (Fin k → ℝ) → ℝ),
    WConv μ X x →
    (∀ s : S, Continuous (q s)) →
    (∃ p : ℝ, 1 ≤ p ∧ ∀ s : S, PolyGrowth (q s) p) →
    Filter.Tendsto
      (fun n : ℕ => ((n : ℝ) ^ (Fintype.card S))⁻¹ *
        ∑ i ∈ Finset.filter Function.Injective Finset.univ,
          ∏ s : S, q s (fun j => x n j (i s)))
      Filter.atTop (𝓝 (∏ s : S, ∫ ω, q s (X ω) ∂μ)) ∧
    Filter.Tendsto
      (fun n : ℕ => ((n : ℝ) ^ (Fintype.card S))⁻¹ *
        ∑ i : S → Fin n, ∏ s : S, q s (fun j => x n j (i s)))
      Filter.atTop (𝓝 (∏ s : S, ∫ ω, q s (X ω) ∂μ))

end Audit.A3039s2
