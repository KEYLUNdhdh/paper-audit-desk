import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s7

open MeasureTheory
noncomputable def dotFun {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∑ i, a i * b i
noncomputable def zstarFun {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ := ⨅ w ∈ S, dotFun c w
noncomputable def WstarFun {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) := {w ∈ S | ∀ v ∈ S, dotFun c w ≤ dotFun c v}
noncomputable def suppFun {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ := ⨆ w ∈ S, dotFun c w
noncomputable def ellSPOFun {d : ℕ} (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ)) (ch c : Fin d → ℝ) : ℝ := (⨆ w ∈ WstarFun S ch, dotFun c w) - zstarFun S c
noncomputable def ellSPOPlusFun {d : ℕ} (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ)) (ch c : Fin d → ℝ) : ℝ := suppFun S (fun i => c i - 2 * ch i) + 2 * dotFun ch (wstar c) - zstarFun S c
noncomputable def riskPlusFun {d : ℕ} (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ)) (μ : Measure (Fin d → ℝ)) (ch : Fin d → ℝ) : ℝ := ∫ c, ellSPOPlusFun S wstar ch c ∂μ
noncomputable def claim_1 : Prop := ∀ (d : ℕ) (S : Set (Fin d → ℝ)), S.Nonempty → IsCompact S → Convex ℝ S → ∀ (wstar : (Fin d → ℝ) → (Fin d → ℝ)), (∀ c, wstar c ∈ WstarFun S c) → ∀ (μ : Measure (Fin d → ℝ)), IsProbabilityMeasure μ → (∀ a : Fin d → ℝ, μ {a} = 0) → (let cbar : Fin d → ℝ := ∫ c, c ∂μ; μ.map (fun c => fun i => 2 * cbar i - c i) = μ) → (∀ y : Fin d → ℝ, riskPlusFun S wstar μ (∫ c, c ∂μ) ≤ riskPlusFun S wstar μ y) ∧ ((interior S).Nonempty → ∀ y : Fin d → ℝ, riskPlusFun S wstar μ y ≤ riskPlusFun S wstar μ (∫ c, c ∂μ) → y = ∫ c, c ∂μ)

end Audit.A3540s7
