import Mathlib
import Audit.A3348
import Audit.A3348s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s16

theorem solution : Audit.A3348.claim_16 ↔ Audit.A3348s16.claim_1 := by
  constructor
  · intro h F p q _ _ _ _ hq D hD h4
    subst hq
    have h' := h F p D hD (by omega)
    constructor
    · intro hp k b hk1 hk2
      exact h'.1 hp.1 k hk1 hk2 b
    · intro hp k b hk1 hk2
      exact h'.2 hp k hk1 hk2 b
  · intro h F _ _ _ p _ D hD h4
    have h' := h F p (Fintype.card F) rfl D hD (by omega)
    constructor
    · intro hp k hk1 hk2 b
      have hprime : Nat.Prime p := by
        rcases CharP.char_is_prime_or_zero F p with hpp | hpp
        · exact hpp
        · exfalso
          rw [hpp] at hp
          obtain ⟨m, hm⟩ := hp
          omega
      exact h'.1 ⟨hp, hprime⟩ k b hk1 hk2
    · intro hp k hk1 hk2 b
      exact h'.2 hp k b hk1 hk2

end Sub.S3348s16
