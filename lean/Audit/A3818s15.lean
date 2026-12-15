import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3818s15

def pauliBasisVecXX : Fin 4 → ZMod 2 := ![0, 0, 1, 1]

def pauliBasisVecXZ : Fin 4 → ZMod 2 := ![0, 1, 1, 0]

def pauliBasisVecZX : Fin 4 → ZMod 2 := ![1, 0, 0, 1]

def pauliBasisVecZZ : Fin 4 → ZMod 2 := ![1, 1, 0, 0]

def orderedPauliBasisCode0 : Fin 4 → (Fin 4 → ZMod 2) :=
  ![pauliBasisVecXX, pauliBasisVecXZ, pauliBasisVecZX, pauliBasisVecZZ]

def claim_1 : Prop :=
  LinearIndependent (ZMod 2) orderedPauliBasisCode0 ∧
    Submodule.span (ZMod 2) (Set.range orderedPauliBasisCode0) = ⊤

end Audit.A3818s15
