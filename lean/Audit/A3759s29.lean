import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s29

def claim_1 : Prop :=
  let V : Set (Fin 3 → ZMod 2) := {v | v 0 + v 1 + v 2 = 0}
  let supports : Set (Finset (Fin 3)) :=
    {S | ∃ v ∈ V, S = Finset.univ.filter (fun i => v i ≠ 0)}
  ∃ S ∈ supports, ∃ T ∈ supports, S ∪ T ∉ supports

end Audit.A3759s29
