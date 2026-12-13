import Mathlib
import Audit.A2738
import Audit.A2738s7

set_option autoImplicit false

namespace Sub.S2738s7

theorem solution : Audit.A2738.claim_7 ↔ Audit.A2738s7.claim_1 := by
  have hnot1 : ¬ Audit.A2738s7.claim_1 := by
    intro h1
    have hiff := h1 (Fin 2) (Fin 2) (SimpleGraph.completeGraph (Fin 2))
      (⊥ : SimpleGraph (Fin 2)) 1
    have hcol : (⊥ : SimpleGraph (Fin 2)).Colorable 1 := by
      refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩
      intro v w h
      cases h
    have hR : 1 ≥ (⊥ : SimpleGraph (Fin 2)).chromaticNumber := by
      first
        | exact SimpleGraph.chromaticNumber_le_of_colorable hcol
        | exact hcol.chromaticNumber_le
        | exact SimpleGraph.Colorable.chromaticNumber_le hcol
        | exact SimpleGraph.colorable_iff_chromaticNumber_le.mp hcol
        | exact SimpleGraph.colorable_iff_chromaticNumber_le.2 hcol
        | simp [SimpleGraph.chromaticNumber, hcol]
    have hL : ¬ ∃ φ : Fin 2 → Fin 1, ∀ u v,
        (SimpleGraph.completeGraph (Fin 2)).Adj u v →
          (⊤ : SimpleGraph (Fin 1)).Adj (φ u) (φ v) := by
      rintro ⟨φ, hφ⟩
      have hadj01 : (SimpleGraph.completeGraph (Fin 2)).Adj 0 1 := by
        show (0 : Fin 2) ≠ 1
        decide
      have hadj := hφ 0 1 hadj01
      have hne : φ 0 ≠ φ 1 := hadj
      exact hne (Subsingleton.elim _ _)
    exact hL (hiff.mpr hR)
  constructor
  · intro h
    exact False.elim (Audit.A2738.refute_claim_7 h)
  · intro h
    exact False.elim (hnot1 h)

end Sub.S2738s7
