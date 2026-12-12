import Mathlib
import Audit.A2580
import Audit.A2580s17

set_option autoImplicit false

namespace Sub.S2580s17

theorem solution : Audit.A2580.claim_17 ↔ Audit.A2580s17.claim_1 := by
  constructor
  · intro _ n Ω instMeas μ instProb A v hv hfin hint hdet
    have hout : ∀ y : Fin n → ℂ, Audit.A2580s17.outerStar y = Audit.A2580.outerM y := by
      intro y
      ext i j
      simp [Audit.A2580.outerM, Audit.A2580s17.outerStar, Matrix.vecMulVec]
    have hentry : ∀ i j, MeasureTheory.Integrable (fun w => Audit.A2580s17.outerStar (v w) i j) μ := by
      intro i j
      have heq : (fun w => Audit.A2580s17.outerStar (v w) i j) = (fun w => v w i * star (v w j)) := by
        funext w
        rfl
      rw [heq]
      exact hint i j
    have hcoeff : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), MeasureTheory.Integrable (fun w => (∏ j ∈ Finset.univ.erase i, A (σ j) j) * Audit.A2580s17.outerStar (v w) (σ i) i) μ := by
      intro σ i
      exact (hentry (σ i) i).const_mul _
    have hprime : ∀ σ : Equiv.Perm (Fin n), MeasureTheory.Integrable (fun w => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ i, (∏ j ∈ Finset.univ.erase i, A (σ j) j) * Audit.A2580s17.outerStar (v w) (σ i) i) μ := by
      intro σ
      exact (MeasureTheory.integrable_finsetSum _ (fun i _ => hcoeff σ i)).const_mul _
    have hlinInt : MeasureTheory.Integrable (fun w => Audit.A2580.linDet17 A (Audit.A2580s17.outerStar (v w))) μ :=
      MeasureTheory.integrable_finsetSum _ (fun σ _ => hprime σ)
    have hdetfun : (fun w => Matrix.det (A - Audit.A2580s17.outerStar (v w))) = (fun w => A.det - Audit.A2580.linDet17 A (Audit.A2580s17.outerStar (v w))) := by
      funext w
      have hr := Audit.A2580.rankDet17 A (v w)
      rw [← hout (v w)] at hr
      exact hr
    rw [hdetfun, MeasureTheory.integral_sub (MeasureTheory.integrable_const _) hlinInt, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    simp only [zero_smul, add_zero]
    rw [(Audit.A2580.detDeriv17 A (Audit.A2580s17.expectedOuterStar μ v)).deriv]
    congr 1
    unfold Audit.A2580.linDet17
    rw [MeasureTheory.integral_finsetSum _ (fun σ _ => hprime σ)]
    apply Finset.sum_congr rfl
    intro σ _
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ (fun i _ => hcoeff σ i)]
    simp [MeasureTheory.integral_const_mul, Audit.A2580s17.expectedOuterStar, Audit.A2580s17.outerStar]
  · intro _
    exact Audit.A2580.prove_claim_17

end Sub.S2580s17
