import Mathlib
import Audit.A2697
import Audit.A2697s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2697s13

theorem solution : Audit.A2697.claim_13 ↔ Audit.A2697s13.claim_1 := by
  have h13 : Audit.A2697.claim_13 := by
    unfold Audit.A2697.claim_13
    intro br hanti h01 hlow
    have h10 := hlow 1 0 (by decide)
    have hz : br (Pi.single 0 1) (Pi.single 1 1) = 0 := by
      rw [hanti, h10]
      simp
    rw [h01] at hz
    have h2 := congrFun hz 2
    simp at h2
  have h1 : Audit.A2697s13.claim_1 := by
    unfold Audit.A2697s13.claim_1
    refine ⟨fun x y t => if 2 ≤ t.val then x 0 * y ⟨t.val - 1, by have ht := t.isLt; omega⟩ else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z
      funext t
      simp only [Pi.add_apply]
      split_ifs <;> ring
    · intro x y z
      funext t
      simp only [Pi.add_apply]
      split_ifs <;> ring
    · intro c x y
      funext t
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    · intro c x y
      funext t
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    · intro i hi1 hi8
      funext t
      have hz0 : (0 : Fin 10).val = 0 := rfl
      simp only [Audit.A2697s13.basisVec, hz0]
      split_ifs <;> omega
    · intro i j hi hj hji
      funext t
      have hz0 : (0 : Fin 10).val = 0 := rfl
      simp only [Audit.A2697s13.basisVec, hz0, Pi.zero_apply]
      split_ifs <;> omega
  exact ⟨fun _ => h1, fun _ => h13⟩

end Sub.S2697s13
