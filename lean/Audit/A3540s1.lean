import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s1

noncomputable def dotR {d : Nat} (c w : Fin d → ℝ) : ℝ := ∑ i, c i * w i
noncomputable def zStarR {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ := ⨅ w ∈ S, dotR c w
noncomputable def wStarSetR {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) := {w | w ∈ S ∧ ∀ u ∈ S, dotR c w ≤ dotR c u}
noncomputable def ellTR {d : Nat} (S : Set (Fin d → ℝ)) (hat c : Fin d → ℝ) : ℝ := (⨆ w ∈ wStarSetR S hat, dotR c w) - zStarR S c
noncomputable def sgnR (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
noncomputable def claim_1 : Prop :=
  let S : Set (Fin 1 → ℝ) := {w | -(1 / 2 : ℝ) ≤ w 0 ∧ w 0 ≤ (1 / 2 : ℝ)}
  S.Nonempty ∧ IsCompact S ∧ Convex ℝ S ∧
  ∀ (hat c : Fin 1 → ℝ), (c 0 = -1 ∨ c 0 = 1) →
    ellTR S hat c = (if sgnR (hat 0) = c 0 then (1 : ℝ) else 0)

end Audit.A3540s1
