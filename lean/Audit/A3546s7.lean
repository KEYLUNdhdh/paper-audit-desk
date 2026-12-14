import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s7

noncomputable def prodMeasure (N : ℕ) : MeasureTheory.Measure (Fin N → ℝ) :=
  MeasureTheory.Measure.pi fun _ => ((MeasureTheory.volume.restrict (Set.Ioi 0)).withDensity fun x : ℝ => ENNReal.ofReal x⁻¹)
def claim_1 : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
  ∀ (thetar thetac : ℕ → ℝ),
  ∀ (Psi : (ℕ → ℝ) → (Fin N → ℝ) → ℝ),
  ∀ (mu_dens : (Fin N → ℝ) → (Fin N → ℝ) → ℝ),
  ∀ (y0 : Fin N → ℝ), (∀ i, 0 < y0 i) →
  ∀ (n : ℕ), 1 ≤ n →
  (∀ i j, 0 < thetar i + thetac j) →
  (∀ i j, thetac j - thetar i < 0 ∧ 0 < thetar i) →
  MeasureTheory.MemLp (fun y => mu_dens y0 y / Psi thetac y * ∏ i : Fin N, y i) 2 (prodMeasure N)

end Audit.A3546s7
