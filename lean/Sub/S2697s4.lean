import Mathlib
import Audit.A2697
import Audit.A2697s4

set_option autoImplicit false

namespace Sub.S2697s4

theorem solution : Audit.A2697.claim_4 ↔ Audit.A2697s4.claim_1 := by
  have h1 : ¬ Audit.A2697.claim_4 := by
    intro h
    let B := Fin 0 → ZMod 2
    have hbrace : Audit.A2697.isBraceMul (fun _ _ : B => 0) := by
      refine ⟨fun a => Subsingleton.elim _ _, fun a => Subsingleton.elim _ _,
        fun a b c => Subsingleton.elim _ _, fun a => ⟨0, Subsingleton.elim _ _⟩,
        fun a b c => Subsingleton.elim _ _⟩
    have hh := h 2 (by norm_num) B (fun _ _ => 0) hbrace 0 ⟨AddEquiv.refl B⟩ (by norm_num) 0
    simp [addOrderOf_zero] at hh
  have h2 : ¬ Audit.A2697s4.claim_1 := by
    intro h
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hbrace : Audit.A2697s4.IsLeftBrace PUnit := by
      intro a b c
      exact Subsingleton.elim _ _
    have hequiv : Nonempty (PUnit ≃+ (Fin 0 → ZMod 2)) :=
      ⟨⟨Equiv.ofUnique PUnit (Fin 0 → ZMod 2), fun x y => Subsingleton.elim _ _⟩⟩
    have hh := h 2 0 PUnit hbrace hequiv (by norm_num) 0
    have h01 : (0 : PUnit) = 1 := Subsingleton.elim _ _
    rw [h01, orderOf_one] at hh
    norm_num at hh
  constructor
  · intro h
    exact absurd h h1
  · intro h
    exact absurd h h2

end Sub.S2697s4
