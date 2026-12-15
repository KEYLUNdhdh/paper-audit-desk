import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3980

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

open Finset

lemma affineIndependent_of_pairwise_inner_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} {x : Fin N → E} (hneg : ∀ i j : Fin N, i ≠ j → inner ℝ (x i) (x j) < 0) :
    AffineIndependent ℝ x := by
  rw [affineIndependent_iff]
  intro s w hw0 hwx e he
  by_contra hwe
  have hpos : ∃ i ∈ s, 0 < w i := by
    by_contra h
    push Not at h
    have hlt : ∑ i ∈ s, w i < 0 := by
      have hsp : 0 < ∑ i ∈ s, -w i := by
        apply Finset.sum_pos'
        · intro i hi
          linarith [h i hi]
        · exact ⟨e, he, neg_pos.mpr (lt_of_le_of_ne (h e he) hwe)⟩
      simpa using hsp
    linarith
  have hneg' : ∃ j ∈ s, w j < 0 := by
    by_contra h
    push Not at h
    have hsp : 0 < ∑ i ∈ s, w i := by
      apply Finset.sum_pos'
      · intro i hi
        linarith [h i hi]
      · exact ⟨e, he, lt_of_le_of_ne (h e he) (Ne.symm hwe)⟩
    linarith
  obtain ⟨i0, hi0s, hi0⟩ := hpos
  obtain ⟨j0, hj0s, hj0⟩ := hneg'
  have hAi : i0 ∈ s.filter (fun i => 0 < w i) := Finset.mem_filter.2 ⟨hi0s, hi0⟩
  have hBj : j0 ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun j => w j < 0) :=
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hj0s, by linarith⟩, hj0⟩
  have hZ : ∑ i ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun i => ¬ w i < 0), w i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h1 : ¬ 0 < w i := (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).2
    have h2 : ¬ w i < 0 := (Finset.mem_filter.1 hi).2
    linarith
  have hZx : ∑ i ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun i => ¬ w i < 0), w i • x i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h1 : ¬ 0 < w i := (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).2
    have h2 : ¬ w i < 0 := (Finset.mem_filter.1 hi).2
    have h3 : w i = 0 := by linarith
    rw [h3, zero_smul]
  have hsum1 : ∑ i ∈ s.filter (fun i => 0 < w i), w i + ∑ i ∈ s.filter (fun i => ¬ 0 < w i), w i = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not s (fun i => 0 < w i) w, hw0]
  have hsum2 : ∑ j ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun j => w j < 0), w j +
      ∑ i ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun i => ¬ w i < 0), w i =
      ∑ i ∈ s.filter (fun i => ¬ 0 < w i), w i := by
    rw [Finset.sum_filter_add_sum_filter_not (s.filter (fun i => ¬ 0 < w i)) (fun i => w i < 0) w]
  have hvec1 : ∑ i ∈ s.filter (fun i => 0 < w i), w i • x i + ∑ i ∈ s.filter (fun i => ¬ 0 < w i), w i • x i = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not s (fun i => 0 < w i) (fun i => w i • x i), hwx]
  have hvec2 : ∑ j ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun j => w j < 0), w j • x j +
      ∑ i ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun i => ¬ w i < 0), w i • x i =
      ∑ i ∈ s.filter (fun i => ¬ 0 < w i), w i • x i := by
    rw [Finset.sum_filter_add_sum_filter_not (s.filter (fun i => ¬ 0 < w i)) (fun i => w i < 0) (fun i => w i • x i)]
  have hA0 : ∑ i ∈ s.filter (fun i => 0 < w i), w i = - ∑ j ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun j => w j < 0), w j := by
    rw [hZ, add_zero] at hsum2
    linarith
  have hAvec : ∑ i ∈ s.filter (fun i => 0 < w i), w i • x i =
      ∑ j ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun j => w j < 0), (-w j) • x j := by
    rw [hZx, add_zero] at hvec2
    have hfirst : ∑ i ∈ s.filter (fun i => 0 < w i), w i • x i = - ∑ i ∈ s.filter (fun i => ¬ 0 < w i), w i • x i := by
      rw [eq_neg_iff_add_eq_zero]
      exact hvec1
    have hBneg : ∑ j ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun j => w j < 0), (-w j) • x j =
        - ∑ j ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun j => w j < 0), w j • x j := by
      simp only [neg_smul]
      rw [Finset.sum_neg_distrib]
    rw [hfirst, hBneg, hvec2]
  have hnorm : ‖∑ i ∈ s.filter (fun i => 0 < w i), w i • x i‖ ^ 2 =
      ∑ i ∈ s.filter (fun i => 0 < w i), ∑ j ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun j => w j < 0), w i * (-w j) * inner ℝ (x i) (x j) := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [hAvec]
    rw [real_inner_comm]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hterm : ∀ i ∈ s.filter (fun i => 0 < w i),
      ∀ j ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun j => w j < 0),
      w i * (-w j) * inner ℝ (x i) (x j) ≤ 0 := by
    intro i hi j hj
    have hi' : 0 < w i := (Finset.mem_filter.1 hi).2
    have hj' : w j < 0 := (Finset.mem_filter.1 hj).2
    have hne : i ≠ j := by
      intro h
      rw [h] at hi'
      linarith
    have hg : inner ℝ (x i) (x j) < 0 := hneg i j hne
    have hwj : 0 < -w j := by linarith
    exact le_of_lt (mul_neg_of_pos_of_neg (mul_pos hi' hwj) hg)
  have hstrict : ∑ i ∈ s.filter (fun i => 0 < w i),
      ∑ j ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun j => w j < 0),
      w i * (-w j) * inner ℝ (x i) (x j) < 0 := by
    have hstep : ∑ i ∈ s.filter (fun i => 0 < w i),
        ∑ j ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun j => w j < 0),
        w i * (-w j) * inner ℝ (x i) (x j) <
        ∑ i ∈ s.filter (fun i => 0 < w i), (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i hi
        exact Finset.sum_nonpos (fun j hj => hterm i hi j hj)
      · refine ⟨i0, hAi, ?_⟩
        have hstep2 : ∑ j ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun j => w j < 0),
            w i0 * (-w j) * inner ℝ (x i0) (x j) <
            ∑ j ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun j => w j < 0), (0 : ℝ) := by
          apply Finset.sum_lt_sum
          · intro j hj
            exact hterm i0 hAi j hj
          · refine ⟨j0, hBj, ?_⟩
            have h1 : 0 < w i0 := hi0
            have h2 : 0 < -w j0 := by linarith
            have h3 : inner ℝ (x i0) (x j0) < 0 := by
              apply hneg
              intro h
              rw [h] at hi0
              linarith
            exact mul_neg_of_pos_of_neg (mul_pos h1 h2) h3
        simpa using hstep2
    simpa using hstep
  have hnonneg : 0 ≤ ∑ i ∈ s.filter (fun i => 0 < w i),
      ∑ j ∈ (s.filter (fun i => ¬ 0 < w i)).filter (fun j => w j < 0),
      w i * (-w j) * inner ℝ (x i) (x j) := by
    rw [← hnorm]
    exact sq_nonneg _
  linarith

lemma exists_pair_le_of_sphere_orthoplex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Module.Finite ℝ E] {D : ℕ} (hD : Module.finrank ℝ E = D) {N : ℕ} (hN : D + 1 < N)
    (x : Fin N → E) (r : ℝ) (hr : ∀ i, ‖x i‖ = r) :
    ∃ i j : Fin N, i ≠ j ∧ ‖x i - x j‖ ^ 2 ≤ 2 * r ^ 2 := by
  by_contra h
  push Not at h
  have hneg : ∀ i j : Fin N, i ≠ j → inner ℝ (x i) (x j) < 0 := by
    intro i j hij
    have h2 : 2 * r ^ 2 < ‖x i - x j‖ ^ 2 := h i j hij
    have h3 : ‖x i - x j‖ ^ 2 = ‖x i‖ ^ 2 - 2 * inner ℝ (x i) (x j) + ‖x j‖ ^ 2 := by
      rw [norm_sub_sq_real]
    rw [h3, hr i, hr j] at h2
    linarith
  have hai : AffineIndependent ℝ x := affineIndependent_of_pairwise_inner_neg hneg
  have hle := hai.card_le_finrank_succ (k := ℝ)
  have hfin : Module.finrank ℝ (vectorSpan ℝ (Set.range x)) ≤ D := by
    rw [← hD]
    exact Submodule.finrank_le _
  rw [Fintype.card_fin] at hle
  omega
/-- Corollary (ii) proof step: Rankin's orthoplex bound for N points on a sphere of radius r in
the D-dimensional space of traceless symmetric m x m matrices, D = C(m+1,2) - 1: if N > D + 1
then some pair has squared distance at most 2 r^2. -/
def claim_5 : Prop :=
  ∀ (m n N : ℕ), 0 < m → 0 < n → n ≤ m →
    ∀ x : Fin N → EuclideanSpace ℝ (Fin (m * (m + 1) / 2 - 1)),
      (∀ i, ‖x i‖ ^ 2 = (n : ℝ) * ((m : ℝ) - n) / m) →
      m * (m + 1) / 2 < N →
      ∃ i j : Fin N, i ≠ j ∧
        (1 / 2) * ‖x i - x j‖ ^ 2 ≤ (n : ℝ) * ((m : ℝ) - n) / m

theorem prove_claim_5 : claim_5 := by
  intro m n N hm hn hnm x hx hN
  have hmm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmn : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hrad : (0 : ℝ) ≤ (n : ℝ) * ((m : ℝ) - n) / m := by
    apply div_nonneg _ (le_of_lt hmm)
    exact mul_nonneg hnn (by linarith)
  have hr : ∀ i, ‖x i‖ = Real.sqrt ((n : ℝ) * ((m : ℝ) - n) / m) := by
    intro i
    rw [← hx i, Real.sqrt_sq (norm_nonneg _)]
  have hD : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m * (m + 1) / 2 - 1))) = m * (m + 1) / 2 - 1 := by
    simp
  have h2m : 2 ≤ m * (m + 1) := by
    have h1 : 1 ≤ m := hm
    have h3 : 2 ≤ m + 1 := by omega
    calc 2 = 1 * 2 := by norm_num
      _ ≤ m * (m + 1) := Nat.mul_le_mul h1 h3
  have hpos : 0 < m * (m + 1) / 2 := Nat.div_pos h2m (by norm_num)
  have hN' : (m * (m + 1) / 2 - 1) + 1 < N := by omega
  obtain ⟨i, j, hij, hle⟩ := exists_pair_le_of_sphere_orthoplex hD hN' x _ hr
  refine ⟨i, j, hij, ?_⟩
  have hsq : Real.sqrt ((n : ℝ) * ((m : ℝ) - n) / m) ^ 2 = (n : ℝ) * ((m : ℝ) - n) / m :=
    Real.sq_sqrt hrad
  nlinarith [hle, hsq]

end Audit.A3980
