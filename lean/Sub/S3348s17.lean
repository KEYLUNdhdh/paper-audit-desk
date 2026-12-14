import Mathlib
import Audit.A3348
import Audit.A3348s17

set_option autoImplicit false

namespace Sub.S3348s17

theorem solution : Audit.A3348.claim_17 ↔ Audit.A3348s17.claim_1 := by
  constructor
  · intro h F p q _ _ _ _ hq
    subst hq
    have hF := h F p
    constructor
    · intro hp k
      exact (hF.1 hp.1 k)
    · intro hp k b hk hkq
      exact hF.2 hp k hk hkq b
  · intro h F _ _ _ p _
    have hF := h F p (Fintype.card F) rfl
    constructor
    · intro hp k
      have hprime : p.Prime := by
        rcases CharP.char_is_prime_or_zero F p with hpr | hz
        · exact hpr
        · exfalso
          rw [Nat.odd_iff] at hp
          rw [hz] at hp
          norm_num at hp
      exact (hF.1 ⟨hp, hprime⟩ k)
    · intro hp k hk hkq b
      exact hF.2 hp k b hk hkq

end Sub.S3348s17
