import Mathlib

set_option autoImplicit false

namespace Audit.A3254s21

def sqDist {F : Type} [Field F] (q r : F × F) : F :=
  (q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2
def pinnedDist {F : Type} [Field F] (P : Set (F × F)) (q : F × F) : Set F :=
  {δ | ∃ r ∈ P, sqDist q r = δ}
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (P : Set (F × F)) (m : ℕ),
    Set.Finite P → Set.ncard P = m → ∀ q ∈ P,
      ((Set.ncard {p : (F × F) × F | p.1 ∈ P ∧ p.2 ∈ pinnedDist P q ∧
          sqDist q p.1 = p.2 ∧ p.2 ≠ 0} : ℝ) ^ 2 /
        (Set.ncard (pinnedDist P q) : ℝ)) ≤
      (Set.ncard {p : (F × F) × (F × F) | p.1 ∈ P ∧ p.2 ∈ P ∧
          sqDist q p.1 = sqDist q p.2 ∧ sqDist q p.1 ≠ 0} : ℝ)

end Audit.A3254s21
