import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s33

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (n k d : Nat) (Enc : (Fin k -> F) -> (Fin n -> F))
    (C : Fin n -> (Fin k -> F)),
    (∀ x : Fin k -> F, Enc x = fun j => ∑ i, C j i * x i) ->
    Submodule.span F (Set.range C) = ⊤

end Audit.A3759s33
