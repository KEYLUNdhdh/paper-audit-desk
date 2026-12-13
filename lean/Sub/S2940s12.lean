import Mathlib
import Audit.A2940
import Audit.A2940s12

set_option autoImplicit false

namespace Sub.S2940s12

theorem solution : Audit.A2940.claim_12 ↔ Audit.A2940s12.claim_1 := by
  constructor
  · intro h
    exact absurd h Audit.A2940.refute_claim_12
  · intro h
    obtain ⟨_, _, T, _, _, himp⟩ := h 1 (fun _ => false) 0
    have hb : Audit.A2940s12.bsGe (n := 1) (fun _ => false) 0 := by
      refine ⟨fun _ => false, fun _ => ∅, ?_, ?_⟩
      · intro i
        exact absurd i.2 (Nat.not_lt_zero _)
      · intro i
        exact absurd i.2 (Nat.not_lt_zero _)
    obtain ⟨p, _, _, hsum, _, _⟩ := himp hb
    have hz : Finset.sum Finset.univ p = 0 := by simp
    omega

end Sub.S2940s12
