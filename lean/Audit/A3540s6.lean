import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s6

def claim_1 : Prop :=
  ∀ (d : ℕ) (S : Set (Fin d → ℝ)) (μ : MeasureTheory.Measure (Fin d → ℝ)),
  S.Nonempty → IsCompact S → Convex ℝ S →
  MeasureTheory.IsProbabilityMeasure μ →
  let dot (c w : Fin d → ℝ) := ∑ i : Fin d, c i * w i
  let Wstar (c : Fin d → ℝ) := {w | w ∈ S ∧ ∀ w' ∈ S, dot c w ≤ dot c w'}
  let zstar (c : Fin d → ℝ) := sInf (Set.image (fun w => dot c w) S)
  let ℓT (ĉ c : Fin d → ℝ) := sSup (Set.image (fun w => dot c w) (Wstar ĉ)) - zstar c
  let RSPO (ĉ : Fin d → ℝ) := ∫ c, ℓT ĉ c ∂μ
  let cbar : Fin d → ℝ := fun i => ∫ c : Fin d → ℝ, c i ∂μ
  (∀ c' : Fin d → ℝ, (∀ ĉ, RSPO c' ≤ RSPO ĉ) → Wstar c' ⊆ Wstar cbar) ∧
  (∀ c' : Fin d → ℝ, (∃! w, w ∈ Wstar c') → Wstar c' ⊆ Wstar cbar → ∀ ĉ, RSPO c' ≤ RSPO ĉ)

end Audit.A3540s6
