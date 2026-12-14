import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s24

noncomputable def symEnergy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) : ℝ :=
  ∑ i, |hA.eigenvalues i|

def claim_1 : Prop :=
  ∀ (Ahalf : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ),
    ∀ (h : ∀ n : ℕ, (Ahalf n).IsHermitian ∧ ∀ i, Ahalf n i i = 0),
      ∃ u v : ℕ → ℝ,
        Filter.Tendsto u Filter.atTop (nhds 0) ∧
        Filter.Tendsto v Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, 1 ≤ n →
          symEnergy (Ahalf n) (h n).1 * (n : ℝ) ^ (-(1 / 2) : ℝ) =
            (n : ℝ) * ((2 / Real.pi) * (∫ x in (-1)..1, |x| * Real.sqrt (1 - x ^ 2)) + u n) ∧
          symEnergy (Ahalf n) (h n).1 * (n : ℝ) ^ (-(1 / 2) : ℝ) =
            (4 / (3 * Real.pi) + v n) * (n : ℝ)

end Audit.A3672s24
