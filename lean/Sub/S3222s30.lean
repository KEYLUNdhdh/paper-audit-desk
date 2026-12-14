import Mathlib
import Audit.A3222
import Audit.A3222s30

set_option autoImplicit false

namespace Sub.S3222s30

open Audit.A3222

private def pathTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]

private lemma pathTwo_val (i j : Fin 2) :
    pathTwo i j = (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℝ) i j := rfl

private lemma pathTwo_graph : sgGraph pathTwo := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

private lemma pathTwo_neg : sgNegEdges pathTwo = 0 := by
  have h1 : (∑ j : Fin 2, if pathTwo 0 j = -1 then (1 : ℝ) else 0) = 0 := by
    rw [Fin.sum_univ_two]
    have ha : ¬ (pathTwo 0 0 = -1) := by
      rw [pathTwo_val]; norm_num
    have hb : ¬ (pathTwo 0 1 = -1) := by
      rw [pathTwo_val]; norm_num
    rw [if_neg ha, if_neg hb]; norm_num
  have h2 : (∑ j : Fin 2, if pathTwo 1 j = -1 then (1 : ℝ) else 0) = 0 := by
    rw [Fin.sum_univ_two]
    have ha : ¬ (pathTwo 1 0 = -1) := by
      rw [pathTwo_val]; norm_num
    have hb : ¬ (pathTwo 1 1 = -1) := by
      rw [pathTwo_val]; norm_num
    rw [if_neg ha, if_neg hb]; norm_num
  unfold sgNegEdges
  rw [Fin.sum_univ_two, h1, h2]
  norm_num

private lemma pathTwo_abs (i j : Fin 2) :
    |pathTwo i j| = sgNext i j + sgNext j i := by
  fin_cases i <;> fin_cases j <;> simp [pathTwo_val, sgNext]

private lemma pathTwo_path : sgPath pathTwo 0 :=
  ⟨by norm_num, by norm_num, pathTwo_graph, pathTwo_neg, pathTwo_abs⟩

private lemma cos_two : Real.cos (Real.pi * (2 : ℝ) / (2 : ℝ)) = -1 := by
  have h : Real.pi * (2 : ℝ) / (2 : ℝ) = Real.pi := by ring
  rw [h, Real.cos_pi]

private lemma cos_one : Real.cos (Real.pi * (1 : ℝ) / (2 : ℝ)) = 0 := by
  have h : Real.pi * (1 : ℝ) / (2 : ℝ) = Real.pi / 2 := by ring
  rw [h, Real.cos_pi_div_two]

theorem solution : Audit.A3222.claim_30 ↔ Audit.A3222s30.claim_1 := by
  constructor
  · intro h
    have h2 := h 2 2 0 0 pathTwo pathTwo (by norm_num) (by norm_num)
      pathTwo_path pathTwo_path
    obtain ⟨hY, _⟩ := h2
    have hq : ¬ ((⟨0, by norm_num⟩ : Fin 2).val + 1 = 2) := by norm_num
    have hnot : ¬ sgEndPair ((⟨1, by norm_num⟩ : Fin 2), (⟨0, by norm_num⟩ : Fin 2)) := by
      intro hpq
      exact hq hpq.2
    have hlt := (hY ((⟨1, by norm_num⟩ : Fin 2), (⟨0, by norm_num⟩ : Fin 2))).2 hnot
    simp only [sgPC, sgI] at hlt
    norm_num only [Fin.val_mk, Nat.cast_ofNat] at hlt
    rw [cos_two, cos_one] at hlt
    norm_num at hlt
  · intro h
    obtain ⟨lam, energy, extraMult, hlam, _, hdis, _, _⟩ :=
      h 2 2 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h21 := hlam 2 (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    have hcast : Real.cos (Real.pi * ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = -1 := by
      norm_num only [Nat.cast_ofNat]
      exact cos_two
    have hcast' : Real.cos (Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 0 := by
      norm_num only [Nat.cast_ofNat]
      exact cos_one
    rw [hcast, hcast'] at h21
    have hd := hdis 2 (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    rcases hd with ⟨_, hcontra⟩ | hlt
    · norm_num at hcontra
    · rw [h21] at hlt
      norm_num at hlt

end Sub.S3222s30
