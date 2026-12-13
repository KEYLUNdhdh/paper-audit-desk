import Mathlib

set_option autoImplicit false

namespace Audit.A2582s4

def rep2 (i : Nat) : Fin 2 → ZMod 3 :=
  fun k => ((i / 3 ^ k.val % 3) : ZMod 3)

def assocSeq (f : (Fin 2 → ZMod 3) → ZMod 3) : List (ZMod 3) :=
  (List.range (3 ^ 2)).map (fun i => f (rep2 i))

def ebfX1 : (Fin 2 → ZMod 3) → ZMod 3 :=
  fun x => x 0

def ebfX2 : (Fin 2 → ZMod 3) → ZMod 3 :=
  fun x => x 1

def ebfX1X2Plus1 : (Fin 2 → ZMod 3) → ZMod 3 :=
  fun x => x 0 * x 1 + 1

def claim_1 : Prop :=
  assocSeq ebfX1 = [0, 1, 2, 0, 1, 2, 0, 1, 2] ∧
  assocSeq ebfX2 = [0, 0, 0, 1, 1, 1, 2, 2, 2] ∧
  assocSeq ebfX1X2Plus1 = [1, 1, 1, 1, 2, 0, 1, 0, 2]

end Audit.A2582s4
