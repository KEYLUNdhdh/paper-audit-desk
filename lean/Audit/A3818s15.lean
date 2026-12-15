import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3818s15

def claim_1 : Prop :=
  let XX : Fin 4 → ZMod 2 := ![1, 0, 1, 0]
  let XZ : Fin 4 → ZMod 2 := ![1, 0, 0, 1]
  let ZX : Fin 4 → ZMod 2 := ![0, 1, 1, 0]
  let ZZ : Fin 4 → ZMod 2 := ![0, 1, 0, 1]
  let v : Fin 4 → (Fin 4 → ZMod 2) :=
    fun i =>
      if i = ⟨0, by omega⟩ then XX
      else if i = ⟨1, by omega⟩ then XZ
      else if i = ⟨2, by omega⟩ then ZX
      else ZZ
  LinearIndependent (R := ZMod 2) (fun x : Fin 4 => v x)

end Audit.A3818s15
