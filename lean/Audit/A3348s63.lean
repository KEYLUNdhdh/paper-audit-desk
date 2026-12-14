import Mathlib

set_option autoImplicit false

namespace Audit.A3348s63

def claim_1 : Prop := ∀ ω : GaloisField 2 7, orderOf ω = 127 → LinearIndependent (ZMod 2) (fun i : Fin 4 => ω ^ i.val)

end Audit.A3348s63
