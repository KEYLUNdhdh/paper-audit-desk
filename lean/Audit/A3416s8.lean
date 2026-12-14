import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s8

def claim_1 : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [Finite F], ∀ (n : ℕ) (α : Fin n → E),
    Module.finrank F (IntermediateField.adjoin F (Set.range α)) =
      Finset.lcm Finset.univ
        (fun i => Module.finrank F (IntermediateField.adjoin F {α i}))

end Audit.A3416s8
