import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s3

noncomputable def dotFun {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∑ i, a i * b i
noncomputable def zstarFun {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ := ⨅ w ∈ S, dotFun c w
noncomputable def WstarFun {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) := {w ∈ S | ∀ v ∈ S, dotFun c w ≤ dotFun c v}
noncomputable def suppFun {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ := ⨆ w ∈ S, dotFun c w
noncomputable def ellSPOFun {d : ℕ} (S : Set (Fin d → ℝ)) (ch c : Fin d → ℝ) : ℝ := (⨆ w ∈ WstarFun S ch, dotFun c w) - zstarFun S c
noncomputable def ellSPOPlusFun {d : ℕ} (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ)) (ch c : Fin d → ℝ) : ℝ := suppFun S (fun i => c i - 2 * ch i) + 2 * dotFun ch (wstar c) - zstarFun S c
noncomputable def claim_1 : Prop := ∀ (d : ℕ) (S : Set (Fin d → ℝ)), S.Nonempty → IsCompact S → Convex ℝ S → ∀ (wstar : (Fin d → ℝ) → (Fin d → ℝ)), (∀ c, wstar c ∈ WstarFun S c) → ∀ c ch : Fin d → ℝ, (ellSPOFun S ch c ≤ ellSPOPlusFun S wstar ch c) ∧ ConvexOn ℝ Set.univ (fun t => ellSPOPlusFun S wstar t c) ∧ (∀ y : Fin d → ℝ, ellSPOPlusFun S wstar ch c + dotFun (fun i => 2 * (wstar c i - wstar (fun j => 2 * ch j - c j) i)) (fun i => y i - ch i) ≤ ellSPOPlusFun S wstar y c)

end Audit.A3540s3
