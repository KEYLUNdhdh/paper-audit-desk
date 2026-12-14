import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s2

noncomputable def dotFun {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∑ i, a i * b i
noncomputable def zstarFun {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ := ⨅ w ∈ S, dotFun c w
noncomputable def WstarFun {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) := {w ∈ S | ∀ v ∈ S, dotFun c w ≤ dotFun c v}
noncomputable def suppFun {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ := ⨆ w ∈ S, dotFun c w
noncomputable def ellSPOFun {d : ℕ} (S : Set (Fin d → ℝ)) (ch c : Fin d → ℝ) : ℝ := (⨆ w ∈ WstarFun S ch, dotFun c w) - zstarFun S c
noncomputable def alphaFun {d : ℕ} (S : Set (Fin d → ℝ)) (ch c : Fin d → ℝ) (α : ℝ) : ℝ := suppFun S (fun i => c i - α * ch i) + α * zstarFun S ch
noncomputable def claim_1 : Prop := ∀ (d : ℕ) (S : Set (Fin d → ℝ)), S.Nonempty → IsCompact S → Convex ℝ S → ∀ ch c : Fin d → ℝ, Antitone (alphaFun S ch c) ∧ Filter.Tendsto (alphaFun S ch c) Filter.atTop (nhds (ellSPOFun S ch c + zstarFun S c))

end Audit.A3540s2
