import Mathlib
import Audit.A3829

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3862

open Audit.A3829

noncomputable def cexM : MDPStruct Unit Bool where
  reward := fun _ _ => 0
  trans := fun _ _ _ => 1
  trans_nonneg := by intros; norm_num
  trans_sum := by intros; simp

noncomputable def cexβ : Unit → Bool → ℝ := fun _ _ => 1 / 2

noncomputable def cexπ : Unit → Bool → ℝ := fun _ a => if a = false then 1 else 0

noncomputable def cexdβ : Unit → ℝ := fun _ => 1

noncomputable def cexqhat : Unit → Bool → ℝ := fun _ _ => 10

noncomputable def cexqtrue : Unit → Bool → ℝ := fun _ _ => 0

noncomputable def cexF : Matrix (Unit × Bool) (Fin 1) ℝ :=
  fun x _ => if x.2 = false then 1 else 2

noncomputable def cexD : Matrix (Unit × Bool) (Unit × Bool) ℝ :=
  fun x y => if x = y then 1 / 2 else 0

theorem cex_gram : cexF.transpose * cexD * cexF = !![5 / 2] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [cexF, cexD, Matrix.mul_apply, Fintype.sum_prod_type]
  norm_num

theorem cex_gram_inv : (cexF.transpose * cexD * cexF)⁻¹ = !![2 / 5] := by
  rw [cex_gram]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]

theorem cex_target : ∀ x : Unit × Bool,
    D1Target cexM cexπ (1 / 2) cexqhat x = 5 := by
  intro x
  simp [D1Target, Bellman, PolicyExp, cexM, cexπ, cexqhat]
  norm_num

theorem cex_target_fun : D1Target cexM cexπ (1 / 2) cexqhat = fun _ => 5 :=
  funext cex_target

theorem cex_num : D1Num cexF cexD (D1Target cexM cexπ (1 / 2) cexqhat) = 4 := by
  unfold D1Num
  rw [cex_target_fun]
  simp only [D1A0SA, cex_gram_inv]
  simp [cexF, cexD, Matrix.mulVec, Matrix.mul_apply, dotProduct,
    Fintype.sum_prod_type]
  norm_num [Fintype.sum_prod_type]

theorem cex_den : D1Den cexF cexD cexπ cexβ = -3 / 10 := by
  unfold D1Den D1DeltaSA
  simp only [D1A0SA, cex_gram_inv]
  simp [cexF, cexD, cexπ, cexβ, Matrix.mulVec, Matrix.mul_apply, dotProduct,
    Fintype.sum_prod_type]
  norm_num [Fintype.sum_prod_type]

theorem cex_qhatvec_false :
    D1QhatVec cexF cexD cexπ cexβ (D1Target cexM cexπ (1 / 2) cexqhat) 0 ((), false)
      = 3 := by
  simp only [D1QhatVec, cex_gram_inv, cex_target_fun]
  simp [cexF, cexD, Matrix.mulVec, Matrix.mul_apply, dotProduct,
    Fintype.sum_prod_type]
  norm_num [Fintype.sum_prod_type]

theorem refute_claim_3 : ¬ Audit.A3829.claim_3 := by
  intro h
  have hπpol : IsPolicyFamily cexπ := by
    intro s
    constructor
    · intro a
      by_cases ha : a = false <;> simp [cexπ, ha]
    · simp [cexπ]
  have hβpol : IsPolicyFamily cexβ := by
    intro s
    constructor
    · intro a
      simp [cexβ]
    · simp [cexβ]
  have hdβ : IsStateDist cexdβ := by
    constructor
    · intro s
      simp [cexdβ]
    · simp [cexdβ]
  have hDoff : ∀ x y : Unit × Bool, x ≠ y → cexD x y = 0 := by
    intro x y hxy
    simp [cexD, hxy]
  have hDdiag : ∀ s a, cexD (s, a) (s, a) = cexdβ s * cexβ s a := by
    intro s a
    simp [cexD, cexdβ, cexβ]
  have hUnit : IsUnit (cexF.transpose * cexD * cexF) := by
    rw [cex_gram, Matrix.isUnit_iff_isUnit_det]
    simp
  have hDenNe : D1Den cexF cexD cexπ cexβ ≠ 0 := by
    rw [cex_den]
    norm_num
  have hThresh : max (D1Num cexF cexD (D1Target cexM cexπ (1 / 2) cexqhat)
      / D1Den cexF cexD cexπ cexβ) 0 ≤ 0 := by
    rw [cex_num, cex_den]
    norm_num
  have h1 := h Unit Bool (Fin 1) cexM cexβ cexπ cexdβ cexqhat cexqtrue
    (1 / 2) 0 cexF cexD hπpol hβpol (fun s a => by simp [cexβ])
    hdβ (by norm_num) (by norm_num) hDoff hDdiag hUnit hDenNe hThresh
  have hRHS : (∑ s, cexdβ s * PolicyExp (cexπ s)
      (fun a => Bellman cexM cexπ (1 / 2) cexqtrue s a)) = 0 := by
    simp [cexdβ, Bellman, PolicyExp, cexM, cexqtrue]
  have hLHS : (∑ s, cexdβ s * PolicyExp (cexπ s)
      (fun a => D1QhatVec cexF cexD cexπ cexβ
        (D1Target cexM cexπ (1 / 2) cexqhat) 0 (s, a))) = 3 := by
    simp [cexdβ, PolicyExp, cexπ]
    simpa using cex_qhatvec_false
  rw [hLHS, hRHS] at h1
  norm_num at h1

end Sub.S3862
