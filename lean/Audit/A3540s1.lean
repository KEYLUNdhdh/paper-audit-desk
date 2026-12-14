import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s1

noncomputable def sgnReal (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
noncomputable def zstar1 (c : ℝ) : ℝ := ⨅ w ∈ Set.Icc (-1/2 : ℝ) (1/2 : ℝ), c * w
noncomputable def Wstar1 (ch : ℝ) : Set ℝ := {w ∈ Set.Icc (-1/2 : ℝ) (1/2 : ℝ) | ∀ v ∈ Set.Icc (-1/2 : ℝ) (1/2 : ℝ), ch * w ≤ ch * v}
noncomputable def ellSPO1 (ch c : ℝ) : ℝ := (⨆ w ∈ Wstar1 ch, c * w) - zstar1 c
noncomputable def claim_1 : Prop := ∀ ch : ℝ, ∀ c : ℝ, c = -1 ∨ c = 1 → ellSPO1 ch c = if sgnReal ch = c then (1 : ℝ) else 0

end Audit.A3540s1
