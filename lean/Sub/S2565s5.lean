import Mathlib
import Audit.A2565
import Audit.A2565s5

set_option autoImplicit false

namespace Sub.S2565s5

theorem solution : Audit.A2565.claim_5 ↔ Audit.A2565s5.claim_1 := by
  have hperm : List.Perm Audit.A2565s5.figureFormula Audit.A2565s5.exampleFormula := by
    unfold Audit.A2565s5.figureFormula Audit.A2565s5.exampleFormula
    apply List.Perm.cons
    apply List.Perm.cons
    apply List.Perm.cons
    apply List.Perm.cons
    apply List.Perm.swap
  have e1 : Audit.A2565s5.UpConflict (Audit.A2565s5.exampleFormula ++ [({Audit.A2565s5.pa} : Finset Audit.A2565s5.Lit), ({Audit.A2565s5.nb} : Finset Audit.A2565s5.Lit), ({Audit.A2565s5.pc} : Finset Audit.A2565s5.Lit)]) := by
    apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pa)
    · decide
    apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.nb)
    · decide
    apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pc)
    · decide
    apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pd)
    · decide
    apply Audit.A2565s5.UpConflict.emptyMem
    decide
  have e2 : Audit.A2565s5.UpConflict (Audit.A2565s5.exampleFormula ++ [({Audit.A2565s5.pa} : Finset Audit.A2565s5.Lit), ({Audit.A2565s5.nc} : Finset Audit.A2565s5.Lit), ({Audit.A2565s5.nd} : Finset Audit.A2565s5.Lit)]) := by
    apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pa)
    · decide
    apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.nc)
    · decide
    apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.nd)
    · decide
    apply Audit.A2565s5.UpConflict.complementary (l := Audit.A2565s5.nb)
    · decide
    · decide
  have e3 : Audit.A2565s5.UpConflict (Audit.A2565s5.exampleFormula ++ [({Audit.A2565s5.pa} : Finset Audit.A2565s5.Lit), ({Audit.A2565s5.pb} : Finset Audit.A2565s5.Lit), ({Audit.A2565s5.pd} : Finset Audit.A2565s5.Lit)]) := by
    apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pa)
    · decide
    apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pb)
    · decide
    apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pc)
    · decide
    apply Audit.A2565s5.UpConflict.complementary (l := Audit.A2565s5.pd)
    · decide
    · decide
  have hasm : ∀ D ∈ Audit.A2565s5.exampleFormula, Audit.A2565s5.pa ∈ D → Audit.A2565s5.IsAsymTaut Audit.A2565s5.exampleFormula (({Audit.A2565s5.na} : Finset Audit.A2565s5.Lit) ∪ D.erase Audit.A2565s5.pa) := by
    intro D hD hpa
    simp [Audit.A2565s5.exampleFormula] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold Audit.A2565s5.IsAsymTaut
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pa)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.nb)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pc)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pd)
      · decide
      apply Audit.A2565s5.UpConflict.emptyMem
      decide
    · exact absurd hpa (by decide)
    · exact absurd hpa (by decide)
    · exact absurd hpa (by decide)
    · unfold Audit.A2565s5.IsAsymTaut
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pa)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.nc)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.nd)
      · decide
      apply Audit.A2565s5.UpConflict.complementary (l := Audit.A2565s5.nb)
      · decide
      · decide
    · exact absurd hpa (by decide)
    · exact absurd hpa (by decide)
    · unfold Audit.A2565s5.IsAsymTaut
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pa)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pb)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pc)
      · decide
      apply Audit.A2565s5.UpConflict.complementary (l := Audit.A2565s5.pd)
      · decide
      · decide
  have rex : Audit.A2565s5.IsRAT Audit.A2565s5.exampleFormula ({Audit.A2565s5.na} : Finset Audit.A2565s5.Lit) Audit.A2565s5.na := by
    refine ⟨by decide, ?_⟩
    intro D hD hpa
    exact hasm D hD hpa
  have hfig : ∀ D ∈ Audit.A2565s5.figureFormula, Audit.A2565s5.pa ∈ D → Audit.A2565s5.IsAsymTaut Audit.A2565s5.figureFormula (({Audit.A2565s5.na} : Finset Audit.A2565s5.Lit) ∪ D.erase Audit.A2565s5.pa) := by
    intro D hD hpa
    simp [Audit.A2565s5.figureFormula] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold Audit.A2565s5.IsAsymTaut
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pa)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.nb)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pc)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pd)
      · decide
      apply Audit.A2565s5.UpConflict.emptyMem
      decide
    · exact absurd hpa (by decide)
    · exact absurd hpa (by decide)
    · exact absurd hpa (by decide)
    · exact absurd hpa (by decide)
    · unfold Audit.A2565s5.IsAsymTaut
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pa)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.nc)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.nd)
      · decide
      apply Audit.A2565s5.UpConflict.complementary (l := Audit.A2565s5.nb)
      · decide
      · decide
    · exact absurd hpa (by decide)
    · unfold Audit.A2565s5.IsAsymTaut
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pa)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pb)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pc)
      · decide
      apply Audit.A2565s5.UpConflict.complementary (l := Audit.A2565s5.pd)
      · decide
      · decide
  have rfig : Audit.A2565s5.IsRAT Audit.A2565s5.figureFormula ({Audit.A2565s5.na} : Finset Audit.A2565s5.Lit) Audit.A2565s5.na := by
    refine ⟨by decide, ?_⟩
    intro D hD hpa
    exact hfig D hD hpa
  have rad : Audit.A2565s5.IsRAT Audit.A2565s5.afterDeletion ({Audit.A2565s5.pb} : Finset Audit.A2565s5.Lit) Audit.A2565s5.pb := by
    refine ⟨by decide, ?_⟩
    intro D hD hnb
    have hdel : Audit.A2565s5.afterDeletion = [({Audit.A2565s5.pa, Audit.A2565s5.pb, Audit.A2565s5.nc} : Finset Audit.A2565s5.Lit), ({Audit.A2565s5.na, Audit.A2565s5.nb, Audit.A2565s5.pc} : Finset Audit.A2565s5.Lit), ({Audit.A2565s5.pb, Audit.A2565s5.pc, Audit.A2565s5.nd} : Finset Audit.A2565s5.Lit), ({Audit.A2565s5.nb, Audit.A2565s5.nc, Audit.A2565s5.pd} : Finset Audit.A2565s5.Lit), ({Audit.A2565s5.na, Audit.A2565s5.nc, Audit.A2565s5.nd} : Finset Audit.A2565s5.Lit), ({Audit.A2565s5.pa, Audit.A2565s5.pc, Audit.A2565s5.pd} : Finset Audit.A2565s5.Lit), ({Audit.A2565s5.pa, Audit.A2565s5.nb, Audit.A2565s5.nd} : Finset Audit.A2565s5.Lit), ({Audit.A2565s5.na} : Finset Audit.A2565s5.Lit)] := by decide
    rw [hdel] at hD
    simp at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hnb (by decide)
    · apply Audit.A2565s5.UpConflict.complementary (l := Audit.A2565s5.pa)
      · decide
      · decide
    · exact absurd hnb (by decide)
    · apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.na)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.nb)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.nc)
      · decide
      apply Audit.A2565s5.UpConflict.complementary (l := Audit.A2565s5.pd)
      · decide
      · decide
    · exact absurd hnb (by decide)
    · exact absurd hnb (by decide)
    · apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.na)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.nb)
      · decide
      apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.nc)
      · decide
      apply Audit.A2565s5.UpConflict.complementary (l := Audit.A2565s5.pd)
      · decide
      · decide
    · exact absurd hnb (by decide)
  have hafter : Audit.A2565s5.UpConflict Audit.A2565s5.afterSecond := by
    apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.pb)
    · decide
    apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.na)
    · decide
    apply Audit.A2565s5.UpConflict.step (l := Audit.A2565s5.nd)
    · decide
    apply Audit.A2565s5.UpConflict.complementary (l := Audit.A2565s5.nc)
    · decide
    · decide
  have hasmAfter : Audit.A2565s5.IsAsymTaut Audit.A2565s5.afterSecond (∅ : Finset Audit.A2565s5.Lit) := by
    unfold Audit.A2565s5.IsAsymTaut
    have hn : Audit.A2565s5.negUnits (∅ : Finset Audit.A2565s5.Lit) = [] := by decide
    rw [hn]
    simpa using hafter
  constructor
  · intro _
    unfold Audit.A2565s5.claim_1
    refine ⟨rfl, rfl, hperm, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, by simp [Audit.A2565s5.exampleFormula], by simp [Audit.A2565s5.exampleFormula], by simp [Audit.A2565s5.exampleFormula], rex, hasm, e1, e2, e3, rfig, rfl, by simp [Audit.A2565s5.afterFirst, Audit.A2565s5.figureFormula], rfl, rad, rfl, hasmAfter, hafter, rfl, by simp [Audit.A2565s5.afterEmpty]⟩
  · intro _
    exact Audit.A2565.prove_claim_5

end Sub.S2565s5
