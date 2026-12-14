import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s2

noncomputable def dotR {d : Nat} (c w : Fin d → ℝ) : ℝ := ∑ i, c i * w i
noncomputable def zStarR {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ := ⨅ w ∈ S, dotR c w
noncomputable def wStarSetR {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) := {w | w ∈ S ∧ ∀ u ∈ S, dotR c w ≤ dotR c u}
noncomputable def ellTR {d : Nat} (S : Set (Fin d → ℝ)) (hat c : Fin d → ℝ) : ℝ := (⨆ w ∈ wStarSetR S hat, dotR c w) - zStarR S c
noncomputable def claim_1 : Prop :=
  ∀ {d : Nat} (S : Set (Fin d → ℝ)), S.Nonempty → IsCompact S → Convex ℝ S →
    ∀ (hat c : Fin d → ℝ),
      Antitone (fun α : ℝ => (⨆ w ∈ S, (dotR c w - α * dotR hat w)) + α * zStarR S hat) ∧
      Filter.Tendsto (fun α : ℝ => (⨆ w ∈ S, (dotR c w - α * dotR hat w)) + α * zStarR S hat) Filter.atTop (nhds (ellTR S hat c + zStarR S c))

end Audit.A3540s2
