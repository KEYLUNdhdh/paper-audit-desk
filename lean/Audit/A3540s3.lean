import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s3

noncomputable def dotR {d : Nat} (c w : Fin d → ℝ) : ℝ := ∑ i, c i * w i
noncomputable def zStarR {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ := ⨅ w ∈ S, dotR c w
noncomputable def wStarSetR {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) := {w | w ∈ S ∧ ∀ u ∈ S, dotR c w ≤ dotR c u}
noncomputable def suppR {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ := ⨆ w ∈ S, dotR c w
noncomputable def ellTR {d : Nat} (S : Set (Fin d → ℝ)) (hat c : Fin d → ℝ) : ℝ := (⨆ w ∈ wStarSetR S hat, dotR c w) - zStarR S c
noncomputable def ellSR {d : Nat} (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ)) (hat c : Fin d → ℝ) : ℝ :=
  suppR S (fun i => c i - 2 * hat i) + 2 * dotR hat (wstar c) - zStarR S c
noncomputable def claim_1 : Prop :=
  ∀ {d : Nat} (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ)),
    S.Nonempty → IsCompact S → Convex ℝ S →
    (∀ c : Fin d → ℝ, wstar c ∈ wStarSetR S c) →
    ∀ c : Fin d → ℝ,
      (∀ hat : Fin d → ℝ, ellTR S hat c ≤ ellSR S wstar hat c) ∧
      ConvexOn ℝ Set.univ (fun hat : Fin d → ℝ => ellSR S wstar hat c) ∧
      ∀ hat : Fin d → ℝ, ∀ tilde : Fin d → ℝ,
        ellSR S wstar hat c + dotR (fun i => 2 * (wstar c i - wstar (fun j => 2 * hat j - c j) i)) (fun i => tilde i - hat i) ≤ ellSR S wstar tilde c

end Audit.A3540s3
