import Mathlib
import Audit.A2974
import Audit.A2974s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2974s8

theorem solution : Audit.A2974.claim_8 ↔ Audit.A2974s8.claim_1 := by
  have hfam6 : Audit.A2974s8.fam.card = 6 := by decide
  have hG4 : Audit.A2974s8.Gfam.card = 4 := by decide
  have hGj2 : Audit.A2974s8.Gj.card = 2 := by decide
  have hFj2 : Audit.A2974s8.Fj.card = 2 := by decide
  have hclaim1 : Audit.A2974s8.claim_1 := by
    refine ⟨1 / 2, ?_, ?_, ?_⟩
    · norm_num [Set.mem_Ioc]
    · rw [hGj2, hG4]
      norm_num
    · rw [hFj2, hfam6]
      norm_num
  have hclaim8 : Audit.A2974.claim_8 := by
    have hdrop4 : (Audit.A2974.dropPoint Audit.A2974s8.fam 1).card = 4 := by decide
    have hdropj2 : (Audit.A2974.atPoint (Audit.A2974.dropPoint Audit.A2974s8.fam 1) 2).card = 2 := by decide
    have hfj2 : (Audit.A2974.atPoint Audit.A2974s8.fam 2).card = 2 := by decide
    have hground : Audit.A2974.ground Audit.A2974s8.fam = {1, 2, 3} := by decide
    refine ⟨Audit.A2974s8.fam, 1, 2, 1 / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA B hB
      simp only [Audit.A2974s8.fam, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [hground]
      decide
    · rw [hground]
      decide
    · rw [hground]
      decide
    · norm_num
    · norm_num
    · norm_num
    · simp only [Audit.A2974.freq, hdropj2, hdrop4]
      norm_num
    · simp only [Audit.A2974.freq, Audit.A2974.step, hfj2, hfam6]
      norm_num
  exact ⟨fun _ => hclaim1, fun _ => hclaim8⟩

end Sub.S2974s8
