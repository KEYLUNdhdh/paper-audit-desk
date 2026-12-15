import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s12

noncomputable def elekesPoints (F : Type) [Field F] (a c : ℤ) : Set (F × F) :=
  {q : F × F | ∃ i ∈ Finset.Icc (1 : ℤ) a, ∃ j ∈ Finset.Icc (1 : ℤ) (2 * a * c),
    q = ((i : F), (j : F))}

noncomputable def elekesLines (F : Type) [Field F] (a c : ℤ) : Set (Set (F × F)) :=
  {l : Set (F × F) | ∃ s ∈ Finset.Icc (1 : ℤ) c, ∃ t ∈ Finset.Icc (1 : ℤ) (a * c),
    l = {q : F × F | q.2 = (s : F) * q.1 + (t : F)}}

noncomputable def elekesIncidences (F : Type) [Field F] (a c : ℤ) : ℕ :=
  Set.ncard {pq : (F × F) × Set (F × F) |
    pq.1 ∈ elekesPoints F a c ∧ pq.2 ∈ elekesLines F a c ∧ pq.1 ∈ pq.2}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (a c : ℤ),
    (∀ p : ℕ, 0 < p → ringChar F = p → 2 * a * c < (p : ℤ)) →
    ((elekesPoints F a c).ncard : ℤ) = 2 * a ^ 2 * c ∧
    ((elekesLines F a c).ncard : ℤ) = a * c ^ 2 ∧
    (∀ l ∈ elekesLines F a c, ((elekesPoints F a c ∩ l).ncard : ℤ) = a) ∧
    ((elekesIncidences F a c : ℤ) = a ^ 2 * c ^ 2)

end Audit.A3254s12
