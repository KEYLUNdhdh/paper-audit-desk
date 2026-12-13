import Mathlib
import Audit.A2892
import Audit.A2892s82

set_option autoImplicit false

namespace Sub.S2892s82

theorem solution : Audit.A2892.claim_82 ↔ Audit.A2892s82.claim_1 := by
  have hnot82 : ¬ Audit.A2892.claim_82 := by
    intro hc
    have hq : Audit.A2892.mxQhyp 1 1 := by
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      exact ⟨0, 1, by norm_num⟩
    obtain ⟨h1, h2, h3⟩ := hc 1 1 hq
    have hg : Audit.A2892.mxGamma (1 / 1) Audit.A2892.mxId := by
      refine ⟨by norm_num [Audit.A2892.mxSL, Audit.A2892.mxId], by norm_num [Audit.A2892.mxId]⟩
    obtain ⟨hfix, hordimp⟩ := h3 Audit.A2892.mxId hg
    have hfin : Audit.A2892.mxFin Audit.A2892.mxId := ⟨1, by norm_num, by decide⟩
    obtain hord | hord | hord := hordimp hfin
    · exact hord.2.2 1 (by norm_num) (by norm_num) (by decide)
    · exact hord.2.2 1 (by norm_num) (by norm_num) (by decide)
    · exact hord.2.2 1 (by norm_num) (by norm_num) (by decide)
  have hnots : ¬ Audit.A2892s82.claim_1 := by
    intro hs
    have h := hs 1 1 1 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨h1, h2, h3⟩ := h
    have hfin : Audit.A2892s82.FiniteOrderM (1, 0, 1 * 0, 1) := ⟨1, by norm_num, by decide⟩
    obtain ⟨m, hmord, hm⟩ := h2 1 0 0 1 (by norm_num) hfin
    obtain rfl | rfl | rfl := hm
    · exact hmord.2 1 (by norm_num) (by norm_num) (by decide)
    · exact hmord.2 1 (by norm_num) (by norm_num) (by decide)
    · exact hmord.2 1 (by norm_num) (by norm_num) (by decide)
  exact iff_of_false hnot82 hnots

end Sub.S2892s82
