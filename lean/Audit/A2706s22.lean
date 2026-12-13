import Mathlib

set_option autoImplicit false

namespace Audit.A2706s22

abbrev Exponent := ZMod 8191

def shifted (X : Finset Exponent) : Finset Exponent :=
  X.image (fun x => x + 1)

def differenceInvariant (X : Finset Exponent) : Finset Exponent :=
  ((X.product X).filter (fun p => p.1 ≠ p.2)).image
    (fun p => p.1 - p.2)

def claim_1 : Prop :=
  ∀ X : Finset Exponent,
    differenceInvariant (shifted X) = differenceInvariant X

end Audit.A2706s22
