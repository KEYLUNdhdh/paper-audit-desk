import Mathlib
import Audit.A3537
import Audit.A3537s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3537s2

theorem solution : Audit.A3537.claim_2 ↔ Audit.A3537s2.claim_1 := by
  constructor
  · intro h
    exfalso
    have h1 := h (ZMod 2) 1 (by decide)
      (fun a ha => by fin_cases a; exact absurd rfl ha; exact ⟨0, rfl⟩)
      1 Nat.one_pos 1 1 (by decide) (by decide) rfl
    rcases h1 with ⟨k, _, hk0, hk1, _⟩
    omega
  · intro h
    exfalso
    have hord : orderOf (1 : (ZMod 2)ˣ) = Fintype.card (ZMod 2) - 1 := by simp
    have h1 := ((h (ZMod 2) 1 1 hord Nat.one_pos).1 1 1).2
    have hiso : Audit.A3537s2.nIsometric1 1 (1 : (ZMod 2)ˣ) 1 :=
      ⟨AlgEquiv.refl, fun _ _ => rfl⟩
    rcases h1.mp hiso with ⟨k, hk0, hk1, _⟩
    omega

end Sub.S3537s2
