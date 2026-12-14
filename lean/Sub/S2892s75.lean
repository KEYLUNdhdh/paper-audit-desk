import Mathlib
import Audit.A2892
import Audit.A2892s75

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s75

theorem solution : Audit.A2892.claim_75 ↔ Audit.A2892s75.claim_1 := by
  apply iff_of_false
  · intro h
    have h1 := h 2 1 (-3) (by norm_num) (by norm_num) (by norm_num)
    have hmem : (⟨1, 1, 1, 1, 0⟩ : Audit.A2892.MxT) ∈ Audit.A2892.mxOrd 1 1 (-3) := by
      show (0:ℤ) < 1 ∧ (0:ℤ) < 1 ∧ (1:ℤ)^2 - 4*1*1 = -3 ∧ (1:ℤ) ∣ 1 ∧ (1:ℤ) ∣ 0 ∧
        IsCoprime (1:ℤ) (0:ℤ) ∧ (1:ℤ)*1^2 + 1*1*0 + 1*0^2 = 1*1
      exact ⟨by norm_num, by norm_num, by norm_num, one_dvd _, one_dvd _,
        ⟨1, 0, by norm_num⟩, by norm_num⟩
    rw [h1] at hmem
    have h2 : (2:ℤ) ∣ 1 := hmem.2.2.2.1
    have h3 : ¬ ((2:ℤ) ∣ 1) := by norm_num
    exact h3 h2
  · intro h
    have h1 := h 2 1 (-3) (by norm_num) (by norm_num) (by norm_num)
    have hmem : ((1, 1, 1, 1, 0) : ℤ × ℤ × ℤ × ℤ × ℤ) ∈ Audit.A2892s75.Qset 1 (-3) := by
      show (0:ℤ) < 1 ∧ (0:ℤ) < 1 ∧ (1:ℤ)^2 - 4*1*1 = -3 ∧ Int.gcd (1:ℤ) (0:ℤ) = 1 ∧
        Audit.A2892s75.quadEvalZ 1 1 1 1 0 = 1
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num [Audit.A2892s75.quadEvalZ]⟩
    rw [h1] at hmem
    obtain ⟨a, b, g, r, s, ht, _⟩ := hmem
    have h1eq : (1:ℤ) = 2 * a := congrArg Prod.fst ht
    omega

end Sub.S2892s75
