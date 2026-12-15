import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2817s2

inductive LieTypeBCF where
  | B (n : ℕ)
  | C (n : ℕ)
  | FFour

def claim_1 : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
    (t : LieTypeBCF)
    (Delta DeltaPlus DeltaSh DeltaShPlus PiSet PiSh : Set V)
    (IsShort IsLong : V → Prop) (g : V),
    PiSh = {x ∈ PiSet | IsShort x} →
    DeltaShPlus = DeltaSh ∩ DeltaPlus →
    DeltaSh = Delta ∩ (Submodule.span ℤ PiSh : Set V) →
    DeltaPlus ⊆ Delta →
    DeltaShPlus ⊆ DeltaPlus →
    g ∈ DeltaPlus \ DeltaShPlus →
    IsShort g →
    ∃ a ∈ DeltaPlus, IsShort a ∧ ∃ b ∈ DeltaPlus, IsLong b ∧ g = a + b

end Audit.A2817s2
