import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2817s1

def claim_1 : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
    (Delta DeltaPlus DeltaSh DeltaShPlus PiSet PiSh : Set V)
    (IsShort : V → Prop)
    (refl : V → (V ≃ₗ[ℂ] V)) (a : V) (w : V ≃ₗ[ℂ] V),
    PiSh = {x ∈ PiSet | IsShort x} →
    DeltaShPlus = DeltaSh ∩ DeltaPlus →
    DeltaSh = Delta ∩ (Submodule.span ℤ PiSh : Set V) →
    DeltaPlus ⊆ Delta →
    DeltaShPlus ⊆ DeltaPlus →
    a ∈ DeltaPlus \ DeltaShPlus →
    w ∈ Subgroup.closure {x | ∃ b ∈ PiSh, refl b = x} →
    w a ∈ DeltaPlus \ DeltaShPlus

end Audit.A2817s1
