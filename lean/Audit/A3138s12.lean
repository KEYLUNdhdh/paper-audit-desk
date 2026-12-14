import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s12

noncomputable def zeroAvg {R : Type*} [CommRing R] {D : ℕ} (P : MvPolynomial (Fin D) R) (A : Fin D → Finset R) : ℝ :=
  letI inst : ∀ x : Fin D → R, Decidable (MvPolynomial.eval x P = 0) := fun x => Classical.propDecidable _
  (∑ x ∈ Fintype.piFinset A, (if MvPolynomial.eval x P = 0 then (1 : ℝ) else 0)) / ∏ i, ((A i).card : ℝ)

def claim_1 : Prop :=
  ∀ (D d : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) (R : Type) [CommRing R] (P : MvPolynomial (Fin D) R) (A : Fin D → Finset R),
    0 < M →
    (∀ i, M ≤ (A i).card) →
    MvPolynomial.totalDegree P ≤ d →
    P ≠ 0 →
    zeroAvg P A ≤ (D * d : ℝ) / (M : ℝ) ∧ zeroAvg P A ≤ C * (1 / (M : ℝ))

end Audit.A3138s12
