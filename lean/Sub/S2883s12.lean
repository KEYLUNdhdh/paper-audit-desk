import Mathlib
import Audit.A2883
import Audit.A2883s12

set_option autoImplicit false

namespace Sub.S2883s12

theorem solution : Audit.A2883.claim_12 ↔ Audit.A2883s12.claim_1 := by
  have h12 : Audit.A2883.claim_12 := by
    refine ⟨?_, ?_, ?_⟩ <;> ext x y <;> fin_cases x <;> fin_cases y <;> rfl
  have hs : Audit.A2883s12.claim_1 := ⟨rfl, rfl, rfl⟩
  exact ⟨fun _ => hs, fun _ => h12⟩

end Sub.S2883s12
