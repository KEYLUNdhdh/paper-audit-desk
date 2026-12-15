import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s6

def claim_1 : Prop :=
  ∀ {A ModA Mor : Type} [Ring A] (Tcal : ModA → Prop)
    (Gen : ModA → ModA → Prop)
    (TorsionClass : (ModA → Prop) → Prop)
    (ExtProjectiveIn : ModA → (ModA → Prop) → Prop)
    (SeqToCokernel : ModA → ModA → ModA → Mor → Prop)
    (LeftApprox : Mor → (ModA → Prop) → Prop)
    (FinendoQuasitilting : ModA → Prop),
    TorsionClass Tcal →
    ((∀ M : ModA, ∃ (B C : ModA) (phi : Mor),
        SeqToCokernel M B C phi ∧ LeftApprox phi Tcal ∧
        ExtProjectiveIn C Tcal) ↔
     ∃ T : ModA, FinendoQuasitilting T ∧ Tcal = Gen T)

end Audit.A2919s6
