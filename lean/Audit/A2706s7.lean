import Mathlib

set_option autoImplicit false

namespace Audit.A2706s7

abbrev Exponent := ZMod 8191

def singerDifferenceInvariant (X : Finset Exponent) : Finset Exponent :=
  ((X.product X).filter (fun p => p.1 ≠ p.2)).image
    (fun p => p.1 - p.2)

def singerOrbit
    (q n : Nat) (X Y : Finset Exponent) : Prop :=
  ∃ i : Fin (q ^ n - 1), Y = X.image (fun x => x + (i : Exponent))

def claim_1 : Prop :=
  ∀ q n k : Nat,
    Nat.Prime q →
    0 < n →
    ∀ X Y : Finset Exponent,
      X.card = q ^ k - 1 →
      Y.card = q ^ k - 1 →
      singerOrbit q n X Y →
      singerDifferenceInvariant X = singerDifferenceInvariant Y

end Audit.A2706s7
