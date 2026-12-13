import Mathlib

set_option autoImplicit false

namespace Audit.A3138s12

noncomputable def zeroProb (D : ℕ) {R : Type*} [CommRing R] (P : MvPolynomial (Fin D) R) (A : Fin D → Finset R) : ℝ := by
  letI : DecidableEq R := Classical.decEq R
  exact ((Fintype.piFinset A).card : ℝ)⁻¹ *
    (((Fintype.piFinset A).filter (fun x => MvPolynomial.eval x P = 0)).card : ℝ)

def claim_1 : Prop :=
  ∀ (D d : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ {R : Type*} [CommRing R] (P : MvPolynomial (Fin D) R),
      P.totalDegree ≤ d →
      ∀ (A : Fin D → Finset R) (M : ℝ), 0 < M →
        (∀ i, M ≤ ((A i).card : ℝ)) →
        P ≠ 0 →
        zeroProb D P A ≤ (D * d : ℝ) / M ∧ zeroProb D P A ≤ C / M

end Audit.A3138s12
