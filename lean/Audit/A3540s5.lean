import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s5

open MeasureTheory
noncomputable def dotFun {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∑ i, a i * b i
noncomputable def zstarFun {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ := ⨅ w ∈ S, dotFun c w
noncomputable def WstarFun {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) := {w ∈ S | ∀ v ∈ S, dotFun c w ≤ dotFun c v}
noncomputable def suppFun {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ := ⨆ w ∈ S, dotFun c w
noncomputable def ellSPOFun {d : ℕ} (S : Set (Fin d → ℝ)) (ch c : Fin d → ℝ) : ℝ := (⨆ w ∈ WstarFun S ch, dotFun c w) - zstarFun S c
noncomputable def ellSPOPlusFun {d : ℕ} (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ)) (ch c : Fin d → ℝ) : ℝ := suppFun S (fun i => c i - 2 * ch i) + 2 * dotFun ch (wstar c) - zstarFun S c
noncomputable def claim_1 : Prop := ∀ (d : ℕ) (X : Type) [MeasurableSpace X] (S : Set (Fin d → ℝ)), S.Nonempty → IsCompact S → Convex ℝ S → ∀ (wstar : (Fin d → ℝ) → (Fin d → ℝ)), (∀ c, wstar c ∈ WstarFun S c) → ∀ (μX : Measure X) (μc : X → Measure (Fin d → ℝ)) (ec : X → (Fin d → ℝ)), IsProbabilityMeasure μX → (∀ x, IsProbabilityMeasure (μc x)) → (∀ x, ∫ c, c ∂(μc x) = ec x) → (∀ᵐ x ∂μX, (WstarFun S (ec x)).ncard = 1) → (∀ x, (μc x).map (fun c => fun i => 2 * ec x i - c i) = μc x) → (∀ x, ∀ a : Fin d → ℝ, (μc x) {a} = 0) → (interior S).Nonempty → ∀ f : X → (Fin d → ℝ), (∀ g : X → (Fin d → ℝ), (∫ x, ∫ c, ellSPOPlusFun S wstar (f x) c ∂(μc x) ∂μX) ≤ ∫ x, ∫ c, ellSPOPlusFun S wstar (g x) c ∂(μc x) ∂μX) → ((∀ᵐ x ∂μX, f x = ec x) ∧ (∀ g : X → (Fin d → ℝ), (∫ x, ∫ c, ellSPOFun S (f x) c ∂(μc x) ∂μX) ≤ ∫ x, ∫ c, ellSPOFun S (g x) c ∂(μc x) ∂μX))

end Audit.A3540s5
