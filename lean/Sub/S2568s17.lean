import Mathlib
import Audit.A2568
import Audit.A2568s17

set_option autoImplicit false

namespace Sub.S2568s17

open MeasureTheory
theorem solution : Audit.A2568.claim_17 ↔ Audit.A2568s17.claim_1 := by
  constructor
  · intro _
    intro n Ω _ μ _ A v hv hdet
    have houter : ∀ w : Fin n → ℂ, Audit.A2568s17.outerProd w = Audit.A2568.outerM w := by
      intro w
      ext i j
      simp [Audit.A2568s17.outerProd, Audit.A2568.outerM, Matrix.vecMulVec]
    have hv' : ∀ i j, Integrable (fun w => Audit.A2568.outerM (v w) i j) μ := by
      intro i j
      have hfun : (fun w => Audit.A2568.outerM (v w) i j) =
          (fun w => Audit.A2568s17.outerProd (v w) i j) := by
        funext w
        rw [houter (v w)]
      rw [hfun]
      exact hv i j
    have hexp : Audit.A2568s17.expectedOuter μ v =
        Matrix.of fun i j => ∫ w, Audit.A2568.outerM (v w) i j ∂μ := by
      ext i j
      have hfun : (fun w => Audit.A2568s17.outerProd (v w) i j) =
          (fun w => Audit.A2568.outerM (v w) i j) := by
        funext w
        rw [houter (v w)]
      simp [Audit.A2568s17.expectedOuter, hfun]
    have key : (∫ w, (A - Audit.A2568.outerM (v w)).det ∂μ) =
        Audit.A2568.act (Matrix.of fun i j => ∫ w, Audit.A2568.outerM (v w) i j ∂μ)
          Matrix.det A := by
      let B := fun w => Audit.A2568.outerM (v w)
      let coeff := fun (σ : Equiv.Perm (Fin n)) (i : Fin n) =>
        ∏ j ∈ Finset.univ.erase i, A (σ j) j
      have h (σ : Equiv.Perm (Fin n)) (i : Fin n) :
          Integrable (fun w => coeff σ i * B w (σ i) i) μ := (hv' _ _).const_mul _
      have h' (σ : Equiv.Perm (Fin n)) :
          Integrable (fun w => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ i, coeff σ i * B w (σ i) i) μ :=
        (integrable_finsetSum _ (fun i _ => h σ i)).const_mul _
      have h'' : Integrable (fun w => Audit.A2568.linDet17 A (Audit.A2568.outerM (v w))) μ :=
        integrable_finsetSum _ (fun σ _ => h' σ)
      simp_rw [Audit.A2568.rankDet17]
      rw [integral_sub (integrable_const _) h'', integral_const, probReal_univ, one_smul]
      unfold Audit.A2568.act
      rw [(Audit.A2568.detDeriv17 _ _).deriv]
      congr 1
      unfold Audit.A2568.linDet17
      rw [integral_finsetSum _ (fun σ _ => h' σ)]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => h σ i)]
      simp [integral_const_mul, coeff, B]
    rw [hexp]
    have hfun : (fun w => Matrix.det (A - Audit.A2568s17.outerProd (v w))) =
        (fun w => Matrix.det (A - Audit.A2568.outerM (v w))) := by
      funext w
      rw [houter (v w)]
    rw [hfun]
    unfold Audit.A2568.act at key
    simpa using key
  · intro _
    exact Audit.A2568.prove_claim_17

end Sub.S2568s17
