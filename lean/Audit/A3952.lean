import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3952

open scoped BigOperators ComplexConjugate Matrix

/- 论文中的 simple mixed graph（无 digon）：Hermitian 邻接矩阵，对角线为 0，
   非对角元取值于 {0, 1, i, -i}。 -/
structure MixedGraph (n : ℕ) where
  H : Matrix (Fin n) (Fin n) ℂ
  hermitian : Hᴴ = H
  diag_zero : ∀ i : Fin n, H i i = 0
  entries : ∀ i j : Fin n,
    H i j = 0 ∨ H i j = 1 ∨ H i j = Complex.I ∨ H i j = -Complex.I

/- 论文中的 converse Dᵀ：把每条弧反向，对应 H(Dᵀ) = H(D)ᵀ。 -/
def converse {n : ℕ} (D : MixedGraph n) : MixedGraph n where
  H := D.H.transpose
  hermitian := by
    ext i j
    have h := congrFun (congrFun D.hermitian j) i
    simpa [Matrix.conjTranspose_apply] using h
  diag_zero := by
    intro i
    exact D.diag_zero i
  entries := by
    intro i j
    exact D.entries j i

/- Proposition 3.1：mixed graph D 与其 converse Dᵀ 有相同的 H-谱（即特征多项式相同）。 -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (D : MixedGraph n), D.H.charpoly = (converse D).H.charpoly

theorem prove_claim_1 : claim_1 := by
  intro n D
  change D.H.charpoly = D.H.transpose.charpoly
  exact (Matrix.charpoly_transpose D.H).symm



def H4 (x y z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 1, 1;
     1, 0, x, -y;
     1, -x, 0, z;
     1, y, -z, 0]

set_option maxHeartbeats 1000000 in
lemma H4_rank_two_iff_sum_zero (x y z : ℂ) :
    (H4 x y z).rank = 2 ↔ x + y + z = 0 := by
  let A := H4 x y z
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  have hdom : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
  constructor
  · intro hrank
    by_contra hs
    have hker0 : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 0 := by
      have hbot : LinearMap.ker A.mulVecLin = ⊥ := by
        rw [Matrix.ker_mulVecLin_eq_bot_iff]
        intro v hv
        have h0 := congrFun hv 0
        have h1 := congrFun hv 1
        have h2 := congrFun hv 2
        have h3 := congrFun hv 3
        simp [A, H4, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four] at h0 h1 h2 h3
        have h1' : v 0 + y * v 1 + (x + y) * v 2 = 0 := by
          linear_combination h1 + y * h0
        have h2' : v 0 - (x + z) * v 1 - z * v 2 = 0 := by
          linear_combination h2 - z * h0
        have hprod2 : (x + y + z) * v 2 = 0 := by
          linear_combination h1' - h3
        have hv2 : v 2 = 0 := (mul_eq_zero.mp hprod2).resolve_left hs
        have hprod1 : (x + y + z) * v 1 = 0 := by
          linear_combination h3 - h2'
        have hv1 : v 1 = 0 := (mul_eq_zero.mp hprod1).resolve_left hs
        have hv3 : v 3 = 0 := by
          have h0' := h0
          rw [hv1, hv2] at h0'
          simpa using h0'
        have hv0 : v 0 = 0 := by
          have h3' := h3
          rw [hv1, hv2] at h3'
          simpa using h3'
        ext i
        fin_cases i <;> assumption
      rw [hbot, finrank_bot]
    have hrank4 : A.rank = 4 := by
      rw [show A.rank = Module.finrank ℂ (LinearMap.range A.mulVecLin) from rfl]
      omega
    rw [hrank] at hrank4
    norm_num at hrank4
  · intro hs
    have hker2 : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 2 := by
      let φ : (Fin 2 → ℂ) →ₗ[ℂ] LinearMap.ker A.mulVecLin :=
        { toFun := fun q =>
            ⟨![-y * q 0 + z * q 1, q 0, q 1, -q 0 - q 1], by
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
              ext i
              fin_cases i
              · simp [A, H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
              · simp [A, H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
                  linear_combination (q 1) * hs
              · simp [A, H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
                  linear_combination -(q 0) * hs
              · simp [A, H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring⟩
          map_add' := by
            intro q₁ q₂
            ext i
            fin_cases i
            · change -y * (q₁ 0 + q₂ 0) + z * (q₁ 1 + q₂ 1) =
                (-y * q₁ 0 + z * q₁ 1) + (-y * q₂ 0 + z * q₂ 1)
              ring
            · change q₁ 0 + q₂ 0 = q₁ 0 + q₂ 0
              rfl
            · change q₁ 1 + q₂ 1 = q₁ 1 + q₂ 1
              rfl
            · change -(q₁ 0 + q₂ 0) - (q₁ 1 + q₂ 1) =
                (-q₁ 0 - q₁ 1) + (-q₂ 0 - q₂ 1)
              ring
          map_smul' := by
            intro c q
            ext i
            fin_cases i
            · change -y * (c * q 0) + z * (c * q 1) =
                c * (-y * q 0 + z * q 1)
              ring
            · change c * q 0 = c * q 0
              rfl
            · change c * q 1 = c * q 1
              rfl
            · change -(c * q 0) - c * q 1 = c * (-q 0 - q 1)
              ring }
      have hbij : Function.Bijective φ := by
        constructor
        · intro q₁ q₂ h
          have hq0 : q₁ 0 = q₂ 0 := by
            have hh := congrArg
              (fun v : LinearMap.ker A.mulVecLin => (v : Fin 4 → ℂ) 1) h
            change q₁ 0 = q₂ 0 at hh
            exact hh
          have hq1 : q₁ 1 = q₂ 1 := by
            have hh := congrArg
              (fun v : LinearMap.ker A.mulVecLin => (v : Fin 4 → ℂ) 2) h
            change q₁ 1 = q₂ 1 at hh
            exact hh
          funext i
          fin_cases i
          · exact hq0
          · exact hq1
        · intro v
          refine ⟨![(v : Fin 4 → ℂ) 1, (v : Fin 4 → ℂ) 2], ?_⟩
          ext i
          fin_cases i
          · have hv := v.property
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
            have h0 := congrFun hv 0
            have h1 := congrFun hv 1
            simp [A, H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1
            change -y * (v : Fin 4 → ℂ) 1 + z * (v : Fin 4 → ℂ) 2 =
              (v : Fin 4 → ℂ) 0
            have htmp : (v : Fin 4 → ℂ) 0 + y * (v : Fin 4 → ℂ) 1 +
                (x + y) * (v : Fin 4 → ℂ) 2 = 0 := by
              linear_combination h1 + y * h0
            have hzero : (v : Fin 4 → ℂ) 0 + y * (v : Fin 4 → ℂ) 1 -
                z * (v : Fin 4 → ℂ) 2 = 0 := by
              linear_combination htmp - (v : Fin 4 → ℂ) 2 * hs
            linear_combination -hzero
          · rfl
          · rfl
          · have hv := v.property
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
            have h0 := congrFun hv 0
            simp [A, H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0
            change -(v : Fin 4 → ℂ) 1 - (v : Fin 4 → ℂ) 2 =
              (v : Fin 4 → ℂ) 3
            linear_combination -h0
      have hfin := LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hbij)
      simpa using hfin.symm
    rw [show A.rank = Module.finrank ℂ (LinearMap.range A.mulVecLin) from rfl]
    omega

def tv (i : Fin 3) : ℂ :=
  match i.val with
  | 0 => 0
  | 1 => Complex.I
  | _ => -Complex.I

/- Lemma 5.4：对 x,y,z∈{0,±i}，H(x,y,z) 的秩为 2 当且仅当全为 0，或三者恰为 0、i、-i 各一个。 -/
def claim_2 : Prop :=
  ∀ a b c : Fin 3,
    (H4 (tv a) (tv b) (tv c)).rank = 2 ↔
      (tv a = 0 ∧ tv b = 0 ∧ tv c = 0) ∨
      (tv a = 0 ∧ tv b = Complex.I ∧ tv c = -Complex.I) ∨
      (tv a = 0 ∧ tv b = -Complex.I ∧ tv c = Complex.I) ∨
      (tv a = Complex.I ∧ tv b = 0 ∧ tv c = -Complex.I) ∨
      (tv a = Complex.I ∧ tv b = -Complex.I ∧ tv c = 0) ∨
      (tv a = -Complex.I ∧ tv b = 0 ∧ tv c = Complex.I) ∨
      (tv a = -Complex.I ∧ tv b = Complex.I ∧ tv c = 0)

theorem prove_claim_2 : claim_2 := by
  intro a b c
  rw [H4_rank_two_iff_sum_zero]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [tv, Complex.ext_iff] <;> norm_num [Complex.I_mul_I]

end Audit.A3952
