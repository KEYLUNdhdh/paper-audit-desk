import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3557

theorem smGeneral (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsUnit A.det) (hAB : IsUnit (A + B).det) :
    (A + B)⁻¹ = A⁻¹ - A⁻¹ * (1 + B * A⁻¹)⁻¹ * B * A⁻¹ := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hQ' : (A + B)⁻¹ * (A + B) = 1 := Matrix.nonsing_inv_mul (A + B) hAB
  have hC : 1 + B * A⁻¹ = (A + B) * A⁻¹ := by
    rw [Matrix.add_mul, hAA]
  have h1 : (A * (A + B)⁻¹) * (1 + B * A⁻¹) = 1 := by
    have e : (A * (A + B)⁻¹) * (1 + B * A⁻¹) = A * ((A + B)⁻¹ * ((A + B) * A⁻¹)) := by
      rw [hC, Matrix.mul_assoc]
    rw [e, Matrix.nonsing_inv_mul_cancel_left (A + B) A⁻¹ hAB, hAA]
  have hCinv : (1 + B * A⁻¹)⁻¹ = A * (A + B)⁻¹ := Matrix.inv_eq_left_inv h1
  have h2 : A⁻¹ * (A * (A + B)⁻¹) = (A + B)⁻¹ :=
    Matrix.nonsing_inv_mul_cancel_left A (A + B)⁻¹ hA
  have h3 : (A + B)⁻¹ * (1 + B * A⁻¹) = A⁻¹ := by
    rw [hC, ← Matrix.mul_assoc, hQ', Matrix.one_mul]
  have h4 : (A + B)⁻¹ + (A + B)⁻¹ * B * A⁻¹ = A⁻¹ := by
    have hh := h3
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc] at hh
    exact hh
  rw [hCinv, h2, eq_sub_iff_add_eq]
  exact h4

theorem smRankOne (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (d : ℂ) (u v : Fin n → ℂ)
    (hA : IsUnit A.det) (hAB : IsUnit (A + d • Matrix.vecMulVec u v).det) :
    (A + d • Matrix.vecMulVec u v)⁻¹
      = A⁻¹ - (d / (1 + d * dotProduct v (A⁻¹.mulVec u))) •
          Matrix.vecMulVec (A⁻¹.mulVec u) (Matrix.vecMul v A⁻¹) := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hAA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  set w : Fin n → ℂ := A⁻¹.mulVec u with hw
  set z : Fin n → ℂ := Matrix.vecMul v A⁻¹ with hz
  set k : ℂ := dotProduct v w with hk
  have hAw : A.mulVec w = u := by
    rw [hw, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  have huu : (1 + d * k) • u = u + (d * k) • u := by
    rw [add_smul, one_smul]
  have hmu : 1 + d * k ≠ 0 := by
    intro h0
    have hwne : w ≠ 0 := by
      intro hw0
      have hk0 : k = 0 := by rw [hk, hw0]; simp
      rw [hk0, mul_zero, add_zero] at h0
      exact one_ne_zero h0
    have hR : (Matrix.vecMulVec u v).mulVec w = k • u := by
      rw [Matrix.vecMulVec_mulVec, ← hk]
      simp
    have hMw : (A + d • Matrix.vecMulVec u v).mulVec w = 0 := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, hR, smul_smul, hAw, ← huu, h0, zero_smul]
    have hMu : IsUnit (A + d • Matrix.vecMulVec u v) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hAB
    have hinj := (Matrix.mulVec_injective_iff_isUnit (A := A + d • Matrix.vecMulVec u v)).mpr hMu
    exact hwne (hinj (by rw [hMw, Matrix.mulVec_zero]))
  have h1 : A⁻¹ * Matrix.vecMulVec u v = Matrix.vecMulVec w v := by
    rw [Matrix.mul_vecMulVec, hw]
  have h2 : Matrix.vecMulVec u v * A⁻¹ = Matrix.vecMulVec u z := by
    rw [Matrix.vecMulVec_mul, hz]
  have h3 : Matrix.vecMulVec w z * A = Matrix.vecMulVec w v := by
    rw [Matrix.vecMulVec_mul, hz, Matrix.vecMul_vecMul, hAA', Matrix.vecMul_one]
  have h4 : Matrix.vecMulVec w z * Matrix.vecMulVec u v = k • Matrix.vecMulVec w v := by
    rw [Matrix.vecMulVec_mul, Matrix.vecMul_vecMul, h1, Matrix.vecMul_vecMulVec, hk,
      Matrix.vecMulVec_smul]
  have h4' : Matrix.vecMulVec u v * Matrix.vecMulVec w z = k • Matrix.vecMulVec u z := by
    rw [Matrix.vecMulVec_mul, Matrix.vecMul_vecMulVec, ← hk, Matrix.vecMulVec_smul]
  have e2 : d / (1 + d * k) + d / (1 + d * k) * (d * k) = d := by
    field_simp
  have hY : (A⁻¹ - (d / (1 + d * k)) • Matrix.vecMulVec w z) *
      (A + d • Matrix.vecMulVec u v) = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, hAA', h1, h3, h4]
    simp only [smul_smul]
    rw [← add_smul, e2, add_sub_cancel_right]
  have hM : (A + d • Matrix.vecMulVec u v) *
      (A⁻¹ - (d / (1 + d * k)) • Matrix.vecMulVec w z) = 1 := by
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, hAA, h2, Matrix.mul_smul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.mul_vecMulVec, hAw, h4']
    simp only [smul_add, smul_smul]
    rw [← add_smul, e2, add_sub_cancel_right]
  exact Matrix.inv_eq_left_inv hY

/-- Lemma 3.8 (Sherman-Morrison Formula): for complex n by n matrices A, B with A and A + B
nonsingular, the inverse of A + B is A inverse minus A inverse (1 + B A inverse) inverse B A
inverse; and when B is the real rank-one perturbation of A given by d times the outer product
of u and v, the same inverse is A inverse minus the scalar d over (1 + d times the real inner
product of v with A inverse u) times the outer product of (A inverse u) and (v transpose A
inverse). -/
def claim_1 : Prop :=
  (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), IsUnit A.det → IsUnit (A + B).det →
      (A + B)⁻¹ = A⁻¹ - A⁻¹ * (1 + B * A⁻¹)⁻¹ * B * A⁻¹) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (d : ℝ) (u v : Fin n → ℝ),
      IsUnit A.det →
      IsUnit (A + (d : ℂ) • Matrix.vecMulVec (fun i => (u i : ℂ)) (fun i => (v i : ℂ))).det →
      (A + (d : ℂ) • Matrix.vecMulVec (fun i => (u i : ℂ)) (fun i => (v i : ℂ)))⁻¹
        = A⁻¹ - ((d : ℂ) / (1 + (d : ℂ) * dotProduct (fun i => (v i : ℂ))
              (A⁻¹.mulVec (fun i => (u i : ℂ))))) •
            Matrix.vecMulVec (A⁻¹.mulVec (fun i => (u i : ℂ)))
              (Matrix.vecMul (fun i => (v i : ℂ)) A⁻¹))

theorem prove_claim_1 : claim_1 := by
  refine ⟨fun n A B hA hAB => smGeneral n A B hA hAB, ?_⟩
  intro n A d u v hA hAB
  exact smRankOne n A (d : ℂ) (fun i => (u i : ℂ)) (fun i => (v i : ℂ)) hA hAB

end Audit.A3557
