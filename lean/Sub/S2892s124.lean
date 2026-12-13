import Mathlib
import Audit.A2892
import Audit.A2892s124

set_option autoImplicit false

namespace Sub.S2892s124

theorem solution : Audit.A2892.claim_124 ↔ Audit.A2892s124.claim_1 := by
  constructor
  · intro h
    unfold Audit.A2892.claim_124 at h
    have hnot : ¬ Audit.A2892.maLiftSize > 100000000000 := by decide
    exact absurd h.2 hnot
  · intro h
    unfold Audit.A2892s124.claim_1 at h
    have hd := h (Fin 3) (fun i => if i = 0 then 313950 else if i = 1 then 789360 else 0) (fun _ => True) (fun _ => True) (fun _ => True) 0 1 (by simp) trivial trivial (by simp) trivial trivial
    have h2 := hd.1 2 (by decide) trivial
    rcases h2 with h2 | h2
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)

end Sub.S2892s124
