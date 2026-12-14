import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s12

open MeasureTheory
noncomputable def pmfRV {Ω β : Type} [MeasurableSpace Ω] (meas : Measure Ω) (R : Ω → β) (b : β) : ℝ :=
  (meas {ω | R ω = b}).toReal
noncomputable def lossRV {Ω β : Type} [MeasurableSpace Ω] (meas : Measure Ω) (R S : Ω → β) : Ω → ℝ :=
  fun ω => Real.log (pmfRV meas R (R ω) / pmfRV meas S (R ω))
noncomputable def subgAtMost {Ω : Type} [MeasurableSpace Ω] (meas : Measure Ω) (X : Ω → ℝ) (tau : ℝ) : Prop :=
  ∀ lam : ℝ, ∫ ω, Real.exp (lam * X ω) ∂meas ≤ Real.exp (lam ^ 2 * tau ^ 2 / 2)
noncomputable def subgDiv {Ω β : Type} [MeasurableSpace Ω] (meas : Measure Ω) (R S : Ω → β) (mu tau : ℝ) : Prop :=
  (∀ b : β, pmfRV meas R b = 0 ↔ pmfRV meas S b = 0) ∧
  (∫ ω, lossRV meas R S ω ∂meas ≤ mu) ∧
  subgAtMost meas (fun ω => lossRV meas R S ω - ∫ x, lossRV meas R S x ∂meas) tau
noncomputable def constructedAsInGame {Ω β : Type} [MeasurableSpace Ω] (meas : Measure Ω) (k : ℕ) (U V : ℕ → Ω → β) (mu tau : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, i ∈ Finset.Icc 1 k → subgDiv meas (U i) (V i) (mu i) (tau i)
noncomputable def claim_1 : Prop :=
  ∀ (Ω β : Type) [MeasurableSpace Ω] [MeasurableSpace β] (meas : Measure Ω) [IsProbabilityMeasure meas]
    (k : ℕ) (mu tau : ℕ → ℝ) (i : ℕ) (U V : ℕ → Ω → β),
    (∀ j : ℕ, j ∈ Finset.Icc 1 k → 0 ≤ mu j ∧ 0 ≤ tau j) →
    (∀ j : ℕ, Measurable (U j) ∧ Measurable (V j)) →
    constructedAsInGame meas k U V mu tau →
    subgDiv meas (fun ω j => U j ω) (fun ω j => V j ω)
      (∑ i ∈ Finset.Icc i k, mu i)
      ((∑ i ∈ Finset.Icc 1 k, tau i ^ 2) ^ ((1 : ℝ) / 2))

end Audit.A3633s12
