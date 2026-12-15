import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3894

open Matrix

noncomputable def frobSq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ i, ∑ j, M i j ^ 2

def claim_2 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n → n ≤ m →
    ∀ (P Q : Matrix (Fin m) (Fin m) ℝ),
      Matrix.transpose P = P → P * P = P → Matrix.trace P = (n : ℝ) →
      Matrix.transpose Q = Q → Q * Q = Q → Matrix.trace Q = (n : ℝ) →
      (P - ((n : ℝ) / m) • 1 = Q - ((n : ℝ) / m) • 1 → P = Q) ∧
      (Real.sqrt ((n : ℝ) - Matrix.trace (P * Q)) =
        (1 / Real.sqrt 2) * Real.sqrt (frobSq (P - Q))) ∧
      (frobSq (P - ((n : ℝ) / m) • 1) = ((n : ℝ) * ((m : ℝ) - n)) / n)

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have hsymm : Matrix.transpose (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hidem : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have htrace : Matrix.trace (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = ((1 : ℕ) : ℝ) := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hmain := h 2 1 (by norm_num) (by norm_num) (by norm_num)
    !![1, 0; 0, 0] !![1, 0; 0, 0] hsymm hidem htrace hsymm hidem htrace
  have hrad := hmain.2.2
  have hval : frobSq ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) - (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) • 1) = 1 / 2 := by
    simp [frobSq, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    norm_num
  rw [hval] at hrad
  norm_num at hrad

noncomputable def leftMul (a : Quaternion ℝ) : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ :=
  LinearMap.mul ℝ (Quaternion ℝ) a

noncomputable def rightMul (b : Quaternion ℝ) : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ :=
  (LinearMap.mul ℝ (Quaternion ℝ)).flip b

noncomputable def invLR (l r : Quaternion ℝ) : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ :=
  (leftMul (-l)).comp (rightMul r)

noncomputable def planeOf (l r : Quaternion ℝ) : Submodule ℝ (Quaternion ℝ) :=
  LinearMap.ker (invLR l r - 1)

def isPureUnit (q : Quaternion ℝ) : Prop := q * q = -1 ∧ ‖q‖ = 1

def claim_1 : Prop :=
  (∀ l r : Quaternion ℝ, isPureUnit l → isPureUnit r → Module.finrank ℝ (planeOf l r) = 2) ∧
  (∀ P : Submodule ℝ (Quaternion ℝ), Module.finrank ℝ P = 2 →
    ∃ l r : Quaternion ℝ, isPureUnit l ∧ isPureUnit r ∧ planeOf l r = P) ∧
  (∀ l r : Quaternion ℝ, planeOf (-l) (-r) = planeOf l r)

def claim_3 : Prop := ∀ l r : Quaternion ℝ, planeOf (-l) (-r) = planeOf l r

theorem prove_claim_3 : claim_3 := by
  intro l r
  have h : invLR (-l) (-r) = invLR l r := by
    ext x
    all_goals simp only [invLR, leftMul, rightMul, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mul_apply', LinearMap.flip_apply, neg_neg]
    all_goals simp only [mul_neg, neg_mul]
  unfold planeOf
  rw [h]

end Audit.A3894
