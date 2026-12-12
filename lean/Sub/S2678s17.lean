import Mathlib
import Audit.A2678
import Audit.A2678s17

set_option autoImplicit false

namespace Sub.S2678s17

open MeasureTheory

theorem solution : Audit.A2678.claim_17 ↔ Audit.A2678s17.claim_1 := by
  have gen : ∀ (d : ℕ) (A : Audit.A2678.Mat d) (Ω : Type) [MeasurableSpace Ω]
      (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
      (v : Ω → Audit.A2678.Vec d),
      (∀ i j, Integrable (fun w => Audit.A2678.outerM (v w) i j) μ) →
      Integrable (fun w => (A - Audit.A2678.outerM (v w)).det) μ →
      (∫ w, (A - Audit.A2678.outerM (v w)).det ∂μ) =
        Audit.A2678.act (Matrix.of fun i j => ∫ w, Audit.A2678.outerM (v w) i j ∂μ)
          Matrix.det A := by
    intro d A Ω _ μ _ v hv _
    let B := fun w => Audit.A2678.outerM (v w)
    let coeff := fun (σ : Equiv.Perm (Fin d)) (i : Fin d) =>
      ∏ j ∈ Finset.univ.erase i, A (σ j) j
    have h (σ : Equiv.Perm (Fin d)) (i : Fin d) :
        Integrable (fun w => coeff σ i * B w (σ i) i) μ := (hv _ _).const_mul _
    have h' (σ : Equiv.Perm (Fin d)) :
        Integrable (fun w => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ i, coeff σ i * B w (σ i) i) μ :=
      (integrable_finsetSum _ (fun i _ => h σ i)).const_mul _
    have h'' : Integrable (fun w => Audit.A2678.linDet17 A (Audit.A2678.outerM (v w))) μ :=
      integrable_finsetSum _ (fun σ _ => h' σ)
    simp_rw [Audit.A2678.rankDet17]
    rw [integral_sub (integrable_const _) h'', integral_const, probReal_univ, one_smul]
    unfold Audit.A2678.act
    rw [(Audit.A2678.detDeriv17 _ _).deriv]
    congr 1
    unfold Audit.A2678.linDet17
    rw [integral_finsetSum _ (fun σ _ => h' σ)]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => h σ i)]
    simp [integral_const_mul, coeff, B]
  constructor
  · intro _
    intro n Ω _ μ _ A v hv hdet
    have houter : ∀ w, Audit.A2678s17.outerProd (v w) = Audit.A2678.outerM (v w) := by
      intro w
      ext i j <;> simp [Audit.A2678s17.outerProd, Audit.A2678.outerM, Matrix.vecMulVec]
    have hentry : ∀ i j, Integrable (fun w => Audit.A2678.outerM (v w) i j) μ := by
      intro i j
      simpa [Audit.A2678.outerM, Matrix.vecMulVec] using hv i j
    have hdetM : Integrable (fun w => (A - Audit.A2678.outerM (v w)).det) μ := by
      simpa [houter] using hdet
    have hexp : (Matrix.of fun i j => ∫ w, Audit.A2678.outerM (v w) i j ∂μ) =
        Audit.A2678s17.expectedOuter μ v := by
      ext i j <;> simp [Audit.A2678s17.expectedOuter, Audit.A2678.outerM, Matrix.vecMulVec]
    have hfun : (fun t : ℂ => (A + t • Audit.A2678s17.expectedOuter μ v).det) =
        (fun t : ℂ => (Matrix.of fun i j =>
          A i j + t * Audit.A2678s17.expectedOuter μ v i j).det) := by
      funext t
      congr 1 <;> ext i j <;> simp
    have hzero : A.det =
        (fun t : ℂ => (Matrix.of fun i j =>
          A i j + t * Audit.A2678s17.expectedOuter μ v i j).det) 0 := by
      congr 1 <;> ext i j <;> simp
    have hmain := gen n A Ω μ v hentry hdetM
    rw [hexp] at hmain
    unfold Audit.A2678.act at hmain
    rw [hfun] at hmain
    simp_rw [← houter] at hmain
    rw [hzero] at hmain
    exact hmain
  · intro _
    exact Audit.A2678.prove_claim_17

end Sub.S2678s17
