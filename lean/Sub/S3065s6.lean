import Mathlib
import Audit.A3065
import Audit.A3065s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3065s6

theorem solution : Audit.A3065.claim_6 ↔ Audit.A3065s6.claim_1 := by
  have key : ∀ {n m : ℕ} (B1 B2 B3 : Matrix (Fin n) (Fin n) ℂ)
      (I : Matrix (Fin n) (Fin m) ℂ),
      Audit.A3065s6.reach {B1, B2, B3} I =
        Audit.A3065.polySpan {Matrix.toLin' B1, Matrix.toLin' B2, Matrix.toLin' B3}
          (Matrix.toLin' I) := by
    intro n m B1 B2 B3 I
    let φ : Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] Module.End ℂ (Fin n → ℂ) :=
      { toFun := Matrix.toLin'
        map_one' := by
          ext v
          simp [Matrix.toLin'_apply]
        map_mul' := by
          intro A B
          ext v
          simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
        map_zero' := by
          ext v
          simp [Matrix.toLin'_apply]
        map_add' := by
          intro A B
          ext v
          simp [Matrix.toLin'_apply, Matrix.add_mulVec]
        commutes' := by
          intro r
          ext v
          simp [Matrix.toLin'_apply, Algebra.algebraMap_eq_smul_one] }
    have hφ : ∀ A : Matrix (Fin n) (Fin n) ℂ, φ A = Matrix.toLin' A := fun A => rfl
    have hmap : (Algebra.adjoin ℂ ({B1, B2, B3} : Set (Matrix (Fin n) (Fin n) ℂ))).map φ =
        Algebra.adjoin ℂ {Matrix.toLin' B1, Matrix.toLin' B2, Matrix.toLin' B3} := by
      rw [AlgHom.map_adjoin]
      congr 1
      ext z
      simp [hφ]
    have hadj : ∀ P : Matrix (Fin n) (Fin n) ℂ,
        P ∈ Algebra.adjoin ℂ ({B1, B2, B3} : Set (Matrix (Fin n) (Fin n) ℂ)) ↔
          Matrix.toLin' P ∈ Algebra.adjoin ℂ
            {Matrix.toLin' B1, Matrix.toLin' B2, Matrix.toLin' B3} := by
      intro P
      constructor
      · intro hP
        have hmem : φ P ∈ (Algebra.adjoin ℂ
            ({B1, B2, B3} : Set (Matrix (Fin n) (Fin n) ℂ))).map φ :=
          Subalgebra.mem_map.mpr ⟨P, hP, rfl⟩
        rw [hmap] at hmem
        rwa [hφ] at hmem
      · intro hP
        rw [← hmap] at hP
        obtain ⟨Q, hQ, hQP⟩ := Subalgebra.mem_map.mp hP
        rw [hφ] at hQP
        have hEq : Q = P := LinearEquiv.injective Matrix.toLin' hQP
        subst hEq
        exact hQ
    unfold Audit.A3065s6.reach Audit.A3065.polySpan
    congr 1
    ext y
    constructor
    · intro hy
      obtain ⟨P, hP, v, rfl⟩ := hy
      refine ⟨Matrix.toLin' P, (hadj P).mp hP, v, ?_⟩
      simp [Matrix.toLin'_apply]
    · intro hy
      obtain ⟨f, hf, e, rfl⟩ := hy
      obtain ⟨P, hPeq⟩ := LinearEquiv.surjective Matrix.toLin' f
      subst hPeq
      refine ⟨P, (hadj P).mpr hf, e, ?_⟩
      simp [Matrix.toLin'_apply]
  have stab_eq : ∀ {n r₁ r₂ r₃ : ℕ} (M : Audit.A3065.FramedRep n r₁ r₂ r₃),
      Audit.A3065.IsStable3 M ↔
        Audit.A3065s6.stabN M.B₁ M.B₂ M.B₃ M.I₁₂ M.I₁₃ M.I₂₃ := by
    intro n r₁ r₂ r₃ M
    unfold Audit.A3065.IsStable3 Audit.A3065s6.stabN
    dsimp only
    rw [key M.B₁ M.B₂ M.B₃ M.I₁₂, key M.B₁ M.B₂ M.B₃ M.I₁₃,
      key M.B₁ M.B₂ M.B₃ M.I₂₃]
  have surj_eq : ∀ {n r₁ r₂ r₃ : ℕ} (M : Audit.A3065.FramedRep n r₁ r₂ r₃),
      Function.Surjective (Audit.A3065.adhmD3 M) ↔
        Function.Surjective
          (Audit.A3065s6.d3Fun M.B₁ M.B₂ M.B₃ M.I₁₂ M.I₁₃ M.I₂₃) := by
    intro n r₁ r₂ r₃ M
    have hfun : ∀ x, Audit.A3065.adhmD3 M x =
        Audit.A3065s6.d3Fun M.B₁ M.B₂ M.B₃ M.I₁₂ M.I₁₃ M.I₂₃ x := by
      intro x
      simp [Audit.A3065.adhmD3, Audit.A3065s6.d3Fun, Matrix.toLin'_apply]
    have hEq : ⇑(Audit.A3065.adhmD3 M) =
        Audit.A3065s6.d3Fun M.B₁ M.B₂ M.B₃ M.I₁₂ M.I₁₃ M.I₂₃ := funext hfun
    rw [hEq]
  constructor
  · intro h n r₁ r₂ r₃ B1 B2 B3 I12 I13 I23 hstab
    let M : Audit.A3065.FramedRep n r₁ r₂ r₃ :=
      ⟨B1, B2, B3, I12, 0, I13, 0, I23, 0⟩
    have hsurj := h n r₁ r₂ r₃ M ((stab_eq M).mpr hstab)
    exact (surj_eq M).mp hsurj
  · intro h n r₁ r₂ r₃ M hstab
    have hsurj := h n r₁ r₂ r₃ M.B₁ M.B₂ M.B₃ M.I₁₂ M.I₁₃ M.I₂₃
      ((stab_eq M).mp hstab)
    exact (surj_eq M).mpr hsurj

end Sub.S3065s6
