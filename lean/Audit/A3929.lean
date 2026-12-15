import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3929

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

open Finset

lemma sphere_pair_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (x : Fin N → E) :
    ∑ i, ∑ j, ‖x i - x j‖ ^ 2 = 2 * ((N : ℝ) * (∑ i, ‖x i‖ ^ 2) - ‖(∑ i, x i)‖ ^ 2) := by
  have hinner : ∑ i, ∑ j, inner ℝ (x i) (x j) = ‖(∑ i, x i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum]
    exact Finset.sum_comm
  have hexp : ∀ i j : Fin N, ‖x i - x j‖ ^ 2 = ‖x i‖ ^ 2 - 2 * inner ℝ (x i) (x j) + ‖x j‖ ^ 2 := by
    intro i j
    rw [norm_sub_sq_real]
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ i, ∑ j, 2 * inner ℝ (x i) (x j) = 2 * ‖(∑ i, x i)‖ ^ 2 := by
    rw [← hinner]
    simp only [Finset.mul_sum]
  rw [h2, Finset.mul_sum]
  ring

lemma exists_pair_le_of_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 2 ≤ N) (x : Fin N → E) (r : ℝ) (hr : ∀ i, ‖x i‖ = r) :
    ∃ i j : Fin N, i ≠ j ∧ ‖x i - x j‖ ^ 2 ≤ 2 * r ^ 2 * (N : ℝ) / ((N : ℝ) - 1) := by
  classical
  by_contra hcon
  push Not at hcon
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hs : ∑ i, ‖x i‖ ^ 2 = (N : ℝ) * r ^ 2 := by
    simp [hr, Finset.sum_const, nsmul_eq_mul]
  have hsum : ∑ i, ∑ j, ‖x i - x j‖ ^ 2 ≤ 2 * (N : ℝ) ^ 2 * r ^ 2 := by
    rw [sphere_pair_sum, hs]
    nlinarith [sq_nonneg ‖(∑ i, x i)‖]
  have hpt : ∀ i j : Fin N, (if i = j then (0 : ℝ) else 2 * r ^ 2 * (N : ℝ) / ((N : ℝ) - 1)) ≤ ‖x i - x j‖ ^ 2 := by
    intro i j
    split_ifs with hij
    · simp
    · exact le_of_lt (hcon i j hij)
  have hconst : ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else 2 * r ^ 2 * (N : ℝ) / ((N : ℝ) - 1)) =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * r ^ 2 * (N : ℝ) / ((N : ℝ) - 1)) := by
    have hrow : ∀ i : Fin N, ∑ j, (if i = j then (0 : ℝ) else 2 * r ^ 2 * (N : ℝ) / ((N : ℝ) - 1)) =
        ((N : ℝ) - 1) * (2 * r ^ 2 * (N : ℝ) / ((N : ℝ) - 1)) := by
      intro i
      have h1 : ∀ j : Fin N, (if i = j then (0 : ℝ) else 2 * r ^ 2 * (N : ℝ) / ((N : ℝ) - 1)) =
          (2 * r ^ 2 * (N : ℝ) / ((N : ℝ) - 1)) - (if i = j then 2 * r ^ 2 * (N : ℝ) / ((N : ℝ) - 1) else 0) := by
        intro j
        split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : ∑ j : Fin N, (if i = j then 2 * r ^ 2 * (N : ℝ) / ((N : ℝ) - 1) else 0) =
          2 * r ^ 2 * (N : ℝ) / ((N : ℝ) - 1) := by
        rw [Finset.sum_ite_eq]
        simp
      rw [h2]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hpair : ∃ i j : Fin N, i ≠ j := by
    have h2 : 2 ≤ N := hN
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hlt : (∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else 2 * r ^ 2 * (N : ℝ) / ((N : ℝ) - 1))) <
      ∑ i, ∑ j, ‖x i - x j‖ ^ 2 := by
    apply Finset.sum_lt_sum
    · intro i _
      exact Finset.sum_le_sum (fun j _ => hpt i j)
    · obtain ⟨i0, j0, hij0⟩ := hpair
      refine ⟨i0, Finset.mem_univ _, ?_⟩
      apply Finset.sum_lt_sum
      · intro j _
        exact hpt i0 j
      · refine ⟨j0, Finset.mem_univ _, ?_⟩
        rw [if_neg hij0]
        exact hcon i0 j0 hij0
  have hone : (N : ℝ) * ((N : ℝ) - 1) * (2 * r ^ 2 * (N : ℝ) / ((N : ℝ) - 1)) = 2 * (N : ℝ) ^ 2 * r ^ 2 := by
    field_simp
  linarith [hsum, hlt, hconst]
/-- The Corollary (i) proof step: Rankin's simplex bound for N points on the sphere of radius r
in the D-dimensional space of traceless symmetric m x m matrices, D = C(m+1,2) - 1. -/
def claim_4 : Prop :=
  ∀ (m n N : ℕ), 0 < m → 0 < n → n ≤ m → 2 ≤ N →
    ∀ x : Fin N → EuclideanSpace ℝ (Fin (m * (m + 1) / 2 - 1)),
      (∀ i, ‖x i‖ ^ 2 = (n : ℝ) * ((m : ℝ) - n) / m) →
      ∃ i j : Fin N, i ≠ j ∧
        (1 / 2) * ‖x i - x j‖ ^ 2 ≤ ((n : ℝ) * ((m : ℝ) - n) / m) * (N : ℝ) / ((N : ℝ) - 1)

theorem prove_claim_4 : claim_4 := by
  intro m n N hm hn hnm hN x hx
  have hmm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmn : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hrad : (0 : ℝ) ≤ (n : ℝ) * ((m : ℝ) - n) / m := by
    apply div_nonneg _ (le_of_lt hmm)
    exact mul_nonneg hnn (by linarith)
  have hr : ∀ i, ‖x i‖ = Real.sqrt ((n : ℝ) * ((m : ℝ) - n) / m) := by
    intro i
    rw [← hx i, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨i, j, hij, hle⟩ := exists_pair_le_of_sphere hN x _ hr
  refine ⟨i, j, hij, ?_⟩
  have hsq : Real.sqrt ((n : ℝ) * ((m : ℝ) - n) / m) ^ 2 = (n : ℝ) * ((m : ℝ) - n) / m :=
    Real.sq_sqrt hrad
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [le_div_iff₀ hN1] at hle
  rw [le_div_iff₀ hN1]
  nlinarith [hle, hsq]

end Audit.A3929
