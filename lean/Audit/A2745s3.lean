import Mathlib

set_option autoImplicit false

namespace Audit.A2745s3

noncomputable def incidentLineNumber (P : Finset (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  Set.ncard {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) | ∃ q ∈ P, q ≠ p ∧ L = affineSpan ℝ {p, q}}

def noncollinearSet (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, c ∉ affineSpan ℝ {a, b}

def claim_1 : Prop :=
  ∀ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
    P.card = n → noncollinearSet P →
    ∃ p ∈ P, (n : ℝ) / 26 + 2 ≤ (incidentLineNumber P p : ℝ)

end Audit.A2745s3
