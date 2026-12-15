import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s1

noncomputable def claim_1 : Prop :=
  let Point := ℝ × ℝ
  let distance : Point → Point → ℝ := fun p q =>
    Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
  let ProperFourColoring : (Point → Fin 4) → Prop := fun f =>
    ∀ p q, distance p q = 1 → f p ≠ f q
  ¬ ∃ f : Point → Fin 4, ProperFourColoring f

end Audit.A3024s1
