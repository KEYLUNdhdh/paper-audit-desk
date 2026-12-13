import Mathlib
import Audit.A2974
import Audit.A2974s7

set_option autoImplicit false

namespace Sub.S2974s7

theorem solution : Audit.A2974.claim_7 ↔ Audit.A2974s7.claim_1 := by
  have huc : Audit.A2974.uc Audit.A2974.exampleFam := by
    unfold Audit.A2974.uc
    decide
  have hground : Audit.A2974.ground Audit.A2974.exampleFam = {1, 2, 3} := by
    decide
  have hG : Audit.A2974.dropPoint Audit.A2974.exampleFam 1 =
      {∅, {2}, {3}, {2, 3}} := by
    decide
  have hatG : Audit.A2974.atPoint (Audit.A2974.dropPoint Audit.A2974.exampleFam 1) 2 =
      {{2}, {2, 3}} := by
    decide
  have hatF : Audit.A2974.atPoint Audit.A2974.exampleFam 2 =
      {{1, 2}, {1, 2, 3}} := by
    decide
  have hGex : Audit.A2974s7.exG = {∅, {2}, {3}, {2, 3}} := by
    decide
  have hatGex : Audit.A2974s7.exG.filter (fun A => 2 ∈ A) =
      {{2}, {2, 3}} := by
    decide
  have hatFex : Audit.A2974s7.exF.filter (fun A => 2 ∈ A) =
      {{1, 2}, {1, 2, 3}} := by
    decide
  have hcardAtG : (Audit.A2974.atPoint
      (Audit.A2974.dropPoint Audit.A2974.exampleFam 1) 2).card = 2 := by
    rw [hatG]
    decide
  have hcardG : (Audit.A2974.dropPoint Audit.A2974.exampleFam 1).card = 4 := by
    rw [hG]
    decide
  have hcardAtF : (Audit.A2974.atPoint Audit.A2974.exampleFam 2).card = 2 := by
    rw [hatF]
    decide
  have hcardF : Audit.A2974.exampleFam.card = 6 := by
    decide
  have hcardAtGex : (Audit.A2974s7.exG.filter (fun A => 2 ∈ A)).card = 2 := by
    rw [hatGex]
    decide
  have hcardGex : Audit.A2974s7.exG.card = 4 := by
    rw [hGex]
    decide
  have hcardAtFex : (Audit.A2974s7.exF.filter (fun A => 2 ∈ A)).card = 2 := by
    rw [hatFex]
    decide
  have hcardFex : Audit.A2974s7.exF.card = 6 := by
    decide
  have hfreqG : Audit.A2974.freq
      (Audit.A2974.dropPoint Audit.A2974.exampleFam 1) 2 = 1 / 2 := by
    unfold Audit.A2974.freq
    rw [hcardAtG, hcardG]
    norm_num
  have hfreqF : Audit.A2974.freq Audit.A2974.exampleFam 2 = 1 / 3 := by
    unfold Audit.A2974.freq
    rw [hcardAtF, hcardF]
    norm_num
  have hstep : Audit.A2974.freq Audit.A2974.exampleFam 2 =
      Audit.A2974.step (Audit.A2974.freq
        (Audit.A2974.dropPoint Audit.A2974.exampleFam 1) 2) := by
    rw [hfreqF, hfreqG]
    unfold Audit.A2974.step
    norm_num
  constructor
  · intro _
    show Audit.A2974s7.exG = {∅, {2}, {3}, {2, 3}} ∧
      Audit.A2974s7.exG.filter (fun A => 2 ∈ A) = {{2}, {2, 3}} ∧
      Audit.A2974s7.exF.filter (fun A => 2 ∈ A) = {{1, 2}, {1, 2, 3}} ∧
      ∃ c : ℝ,
        c = ((Audit.A2974s7.exG.filter (fun A => 2 ∈ A)).card : ℝ) /
          (Audit.A2974s7.exG.card : ℝ) ∧
        c = 1 / 2 ∧
        ((Audit.A2974s7.exF.filter (fun A => 2 ∈ A)).card : ℝ) /
          (Audit.A2974s7.exF.card : ℝ) = 1 / 3 ∧
        ((Audit.A2974s7.exF.filter (fun A => 2 ∈ A)).card : ℝ) /
          (Audit.A2974s7.exF.card : ℝ) = 1 / (1 + 2 * (1 - c) / c)
    refine ⟨hGex, hatGex, hatFex, 1 / 2, ?_, by norm_num, ?_, ?_⟩
    · rw [hcardAtGex, hcardGex]
      norm_num
    · rw [hcardAtFex, hcardFex]
      norm_num
    · rw [hcardAtFex, hcardFex]
      norm_num
  · intro _
    show Audit.A2974.uc Audit.A2974.exampleFam ∧
      Audit.A2974.ground Audit.A2974.exampleFam = {1, 2, 3} ∧
      Audit.A2974.dropPoint Audit.A2974.exampleFam 1 =
        {∅, {2}, {3}, {2, 3}} ∧
      Audit.A2974.atPoint (Audit.A2974.dropPoint Audit.A2974.exampleFam 1) 2 =
        {{2}, {2, 3}} ∧
      Audit.A2974.atPoint Audit.A2974.exampleFam 2 =
        {{1, 2}, {1, 2, 3}} ∧
      Audit.A2974.freq (Audit.A2974.dropPoint Audit.A2974.exampleFam 1) 2 =
        1 / 2 ∧
      Audit.A2974.freq Audit.A2974.exampleFam 2 = 1 / 3 ∧
      Audit.A2974.freq Audit.A2974.exampleFam 2 =
        Audit.A2974.step (Audit.A2974.freq
          (Audit.A2974.dropPoint Audit.A2974.exampleFam 1) 2)
    exact ⟨huc, hground, hG, hatG, hatF, hfreqG, hfreqF, hstep⟩

end Sub.S2974s7
