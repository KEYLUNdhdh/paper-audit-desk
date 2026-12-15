import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4058

open Function Set

/-- Hall's marriage theorem (th:hall): for a bipartite graph given by a relation
    between finite vertex classes L and R with |L| <= |R|, a matching covering L
    exists iff every subset of L has at least as many neighbors in R. -/
def claim_1 : Prop :=
  ∀ (L R : Type) [Fintype L] [Fintype R] [DecidableEq R],
    ∀ (r : L → R → Prop) [DecidableRel r],
      (Fintype.card L ≤ Fintype.card R) →
      ((∃ f : L → R, Function.Injective f ∧ ∀ l : L, r l (f l)) ↔
        (∀ S : Finset L, S.card ≤ (Finset.univ.filter (fun b : R => ∃ l ∈ S, r l b)).card))

theorem prove_claim_1 : claim_1 := by
  intro L R _ _ _ r _ hcard
  exact (Fintype.all_card_le_filter_rel_iff_exists_injective r).symm

end Audit.A4058
