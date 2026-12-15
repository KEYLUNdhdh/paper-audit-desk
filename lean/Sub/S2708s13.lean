import Mathlib
import Audit.A2708
import Audit.A2708s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2708s13

theorem solution : Audit.A2708.claim_13 ↔ Audit.A2708s13.claim_1 := by
  constructor
  · intro _
    intro n c k1 k2 hk
    unfold Audit.A2708s13.Nge
    apply Finset.card_mono
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    omega
  · intro _
    intro n G k1 k2 hk
    unfold Audit.A2708.Ngeof
    apply Finset.card_mono
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    omega

end Sub.S2708s13
