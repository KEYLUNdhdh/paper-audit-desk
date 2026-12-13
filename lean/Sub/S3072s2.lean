import Mathlib
import Audit.A3072
import Audit.A3072s2

set_option autoImplicit false

namespace Sub.S3072s2

theorem solution : Audit.A3072.claim_2 ↔ Audit.A3072s2.claim_1 := by
  have h1 : Audit.A3072.commonLCM 1 = 1 := by
    norm_num [Audit.A3072.commonLCM]
  constructor
  · intro h
    unfold Audit.A3072s2.claim_1
    refine ⟨?_, ?_, ?_⟩
    · intro a b k hk
      obtain ⟨hk0, hk1, hdvd, heq⟩ := hk
      interval_cases k
      · constructor
        · left
          simpa using heq
        · left
          linarith
      · constructor
        · right
          simpa using heq
        · right
          linarith
    · exact ⟨2, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h
    unfold Audit.A3072.claim_2
    intro a b hb
    constructor
    · intro hex
      obtain ⟨k, hk0, hk1, hdvd, heqpaper⟩ := hex
      have heq : a - 2 * b = -k * b := by
        unfold Audit.A3072.paperEquation at heqpaper
        rw [h1] at heqpaper
        simpa using heqpaper
      interval_cases k
      · left
        linarith
      · right
        linarith
    · intro hor
      cases hor with
      | inl hor =>
        refine ⟨0, by norm_num, by norm_num, by norm_num, ?_⟩
        unfold Audit.A3072.paperEquation
        rw [h1]
        have heq : a - 2 * b = 0 := by linarith
        simpa using heq
      | inr hor =>
        refine ⟨1, by norm_num, by norm_num, by norm_num, ?_⟩
        unfold Audit.A3072.paperEquation
        rw [h1]
        have heq : a - 2 * b = -b := by linarith
        simpa using heq

end Sub.S3072s2
