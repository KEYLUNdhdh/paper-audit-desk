import Mathlib
import Audit.A2878
import Audit.A2878s7

set_option autoImplicit false

namespace Sub.S2878s7

theorem solution : Audit.A2878.claim_7 ↔ Audit.A2878s7.claim_1 := by
  have hLfalse : ¬ Audit.A2878.claim_7 := Audit.A2878.refute_claim_7
  have hRfalse : ¬ Audit.A2878s7.claim_1 := by
    intro h
    have hcol : Nonempty ((⊥ : SimpleGraph (Fin 2)).Coloring (Fin 1)) := by
      refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩
      intro a b hab
      cases hab
    have hchi : Audit.A2878s7.paperChi (⊥ : SimpleGraph (Fin 2)) ≤ 1 :=
      Nat.sInf_le hcol
    have hiff := h (Fin 2) (Fin 2) (SimpleGraph.completeGraph (Fin 2))
      (⊥ : SimpleGraph (Fin 2)) 1
    have hleftfalse : ¬ ∃ φ : Fin 2 → Fin 1,
        ∀ ⦃a b : Fin 2⦄, (SimpleGraph.completeGraph (Fin 2)).Adj a b → φ a ≠ φ b := by
      rintro ⟨φ, hφ⟩
      have hadj : (SimpleGraph.completeGraph (Fin 2)).Adj 0 1 := by
        show (0 : Fin 2) ≠ 1
        decide
      exact hφ hadj (Subsingleton.elim _ _)
    exact hleftfalse (hiff.mpr hchi)
  exact iff_of_false hLfalse hRfalse

end Sub.S2878s7
