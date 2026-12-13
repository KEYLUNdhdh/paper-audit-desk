import Mathlib
import Audit.A2573
import Audit.A2573s5

set_option autoImplicit false

namespace Sub.S2573s5

open Audit.A2573s5
theorem solution : Audit.A2573.claim_5 ↔ Audit.A2573s5.claim_1 := by
  constructor
  · intro _
    have hIsAt3 : ∀ (F : List (Finset Lit)) (x y z : Lit) (C : Finset Lit),
        C = {x, y, z} →
        UpConf (F ++ [{negLit x}, {negLit y}, {negLit z}]) → IsAt F C := by
      intro F x y z C hC hU
      subst hC
      refine ⟨[{negLit x}, {negLit y}, {negLit z}], ?_, ?_, hU⟩
      · intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> simp
      · intro D hD
        simp at hD
        rcases hD with rfl | rfl | rfl
        · exact ⟨x, by simp, rfl⟩
        · exact ⟨y, by simp, rfl⟩
        · exact ⟨z, by simp, rfl⟩
    have hU1t : UpConf (Ftext ++ [{va}, {negLit vb}, {vc}]) := by
      refine UpConf.step (l := va) ?_ ?_
      · decide
      refine UpConf.step (l := negLit vb) ?_ ?_
      · decide
      refine UpConf.step (l := vc) ?_ ?_
      · decide
      refine UpConf.complementary (l := vd) ?_ ?_
      · decide
      · decide
    have hU2t : UpConf (Ftext ++ [{va}, {negLit vc}, {negLit vd}]) := by
      refine UpConf.step (l := va) ?_ ?_
      · decide
      refine UpConf.step (l := negLit vc) ?_ ?_
      · decide
      refine UpConf.step (l := negLit vd) ?_ ?_
      · decide
      refine UpConf.complementary (l := vb) ?_ ?_
      · decide
      · decide
    have hU3t : UpConf (Ftext ++ [{va}, {vb}, {vd}]) := by
      refine UpConf.step (l := va) ?_ ?_
      · decide
      refine UpConf.step (l := vb) ?_ ?_
      · decide
      refine UpConf.step (l := vd) ?_ ?_
      · decide
      refine UpConf.complementary (l := vc) ?_ ?_
      · decide
      · decide
    have hU1f : UpConf (Ffig ++ [{va}, {negLit vb}, {vc}]) := by
      refine UpConf.step (l := va) ?_ ?_
      · decide
      refine UpConf.step (l := negLit vb) ?_ ?_
      · decide
      refine UpConf.step (l := vc) ?_ ?_
      · decide
      refine UpConf.complementary (l := vd) ?_ ?_
      · decide
      · decide
    have hU2f : UpConf (Ffig ++ [{va}, {negLit vc}, {negLit vd}]) := by
      refine UpConf.step (l := va) ?_ ?_
      · decide
      refine UpConf.step (l := negLit vc) ?_ ?_
      · decide
      refine UpConf.step (l := negLit vd) ?_ ?_
      · decide
      refine UpConf.complementary (l := vb) ?_ ?_
      · decide
      · decide
    have hU3f : UpConf (Ffig ++ [{va}, {vb}, {vd}]) := by
      refine UpConf.step (l := va) ?_ ?_
      · decide
      refine UpConf.step (l := vb) ?_ ?_
      · decide
      refine UpConf.step (l := vd) ?_ ?_
      · decide
      refine UpConf.complementary (l := vc) ?_ ?_
      · decide
      · decide
    have hR1 : UpConf (FafterDelete ++ [{negLit vb}, {va}, {negLit vc}]) := by
      refine UpConf.complementary (l := va) ?_ ?_
      · decide
      · decide
    have hR2 : UpConf (FafterDelete ++ [{negLit vb}, {vc}, {negLit vd}]) := by
      refine UpConf.step (l := negLit va) ?_ ?_
      · decide
      refine UpConf.step (l := vc) ?_ ?_
      · decide
      refine UpConf.complementary (l := vb) ?_ ?_
      · decide
      · decide
    have hR3 : UpConf (FafterDelete ++ [{negLit vb}, {negLit va}, {vd}]) := by
      refine UpConf.step (l := negLit va) ?_ ?_
      · decide
      refine UpConf.step (l := negLit vb) ?_ ?_
      · decide
      refine UpConf.step (l := vd) ?_ ?_
      · decide
      refine UpConf.complementary (l := vc) ?_ ?_
      · decide
      · decide
    have hU5 : UpConf FafterSecond := by
      refine UpConf.step (l := negLit va) ?_ ?_
      · decide
      refine UpConf.step (l := vb) ?_ ?_
      · decide
      refine UpConf.step (l := negLit vd) ?_ ?_
      · decide
      refine UpConf.complementary (l := vc) ?_ ?_
      · decide
      · decide
    have hAt : ∀ D ∈ Ftext, va ∈ D → IsAt Ftext ({negLit va} ∪ D.erase va) := by
      intro D hD hva
      simp [Ftext] at hD
      rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hIsAt3 Ftext (negLit va) vb (negLit vc) _ (by decide) hU1t
      · exact absurd hva (by decide)
      · exact absurd hva (by decide)
      · exact absurd hva (by decide)
      · exact hIsAt3 Ftext (negLit va) vc vd _ (by decide) hU2t
      · exact absurd hva (by decide)
      · exact absurd hva (by decide)
      · exact hIsAt3 Ftext (negLit va) (negLit vb) (negLit vd) _ (by decide) hU3t
    have hAtFig : ∀ D ∈ Ffig, va ∈ D → IsAt Ffig ({negLit va} ∪ D.erase va) := by
      intro D hD hva
      simp [Ffig] at hD
      rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hIsAt3 Ffig (negLit va) vb (negLit vc) _ (by decide) hU1f
      · exact absurd hva (by decide)
      · exact absurd hva (by decide)
      · exact absurd hva (by decide)
      · exact absurd hva (by decide)
      · exact hIsAt3 Ffig (negLit va) vc vd _ (by decide) hU2f
      · exact absurd hva (by decide)
      · exact hIsAt3 Ffig (negLit va) (negLit vb) (negLit vd) _ (by decide) hU3f
    have hRatText : RatOn Ftext {negLit va} (negLit va) := by
      refine ⟨by simp, ?_⟩
      intro D hD hneg
      exact hAt D hD hneg
    have hRatFig : RatOn Ffig {negLit va} (negLit va) := by
      refine ⟨by simp, ?_⟩
      intro D hD hneg
      exact hAtFig D hD hneg
    have hRatDel : RatOn FafterDelete {vb} vb := by
      refine ⟨by simp, ?_⟩
      intro D hD hneg
      have hD' : D ∈ (Ffig ++ [{negLit va}]).erase {negLit va, vb, vd} := hD
      have hmem : D ∈ Ffig ++ [{negLit va}] := List.mem_of_mem_erase hD'
      have hD0 : D ∈ Ffig ∨ D = {negLit va} := by simpa using hmem
      rcases hD0 with hD | rfl
      · simp [Ffig] at hD
        rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hneg (by decide)
        · exact hIsAt3 FafterDelete vb (negLit va) vc _ (by decide) hR1
        · exact absurd hneg (by decide)
        · exact hIsAt3 FafterDelete vb (negLit vc) vd _ (by decide) hR2
        · exact absurd hneg (by decide)
        · exact absurd hneg (by decide)
        · exact absurd hneg (by decide)
        · exact hIsAt3 FafterDelete vb va (negLit vd) _ (by decide) hR3
      · exact absurd hneg (by decide)
    refine ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, hAt, hRatText, hU1t, by decide, hU2t, by decide, hU3t, by decide, by decide, hRatFig, hRatDel, hU5, by simp⟩
  · intro _
    exact Audit.A2573.prove_claim_5

end Sub.S2573s5
