import Mathlib

set_option autoImplicit false

namespace Audit.A2745s2

noncomputable def DetLines (P : Finset (EuclideanSpace ℝ (Fin 2))) : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  {L | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ L = affineSpan ℝ {p, q}}

noncomputable def dNum (P : Finset (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  Set.ncard {L | L ∈ DetLines P ∧ p ∈ L}

noncomputable def lNum (P : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℕ) : ℕ :=
  Set.ncard {L | L ∈ DetLines P ∧ ((P : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard = r}

def claim_1 : Prop :=
  ∀ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))), P.card = n →
    ∑ p ∈ P, dNum P p = ∑ r ∈ Finset.Ico 2 (n + 1), r * lNum P r

end Audit.A2745s2
