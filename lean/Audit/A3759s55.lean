import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s55

def LocLe (F : Type) [Field F] [DecidableEq F] (n k : Nat)
    (enc : (Fin k -> F) -> (Fin n -> F)) (i : Fin n) (r : Nat) : Prop :=
  exists R : Finset (Fin n), R.card <= r /\ i ∉ R /\
    forall x y : Fin k -> F, (forall j, j ∈ R -> enc x j = enc y j) -> enc x i = enc y i
def claim_1 : Prop :=
  forall (F : Type) [Field F] [DecidableEq F] (n k r d : Nat)
    (enc : (Fin k -> F) -> (Fin n -> F)) (last : Finset (Fin n)),
    last.card = d - 2 ->
    forall i, i ∈ last -> LocLe F n k enc i k

end Audit.A3759s55
