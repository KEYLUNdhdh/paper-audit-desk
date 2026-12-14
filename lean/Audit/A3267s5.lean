import Mathlib

set_option autoImplicit false

namespace Audit.A3267s5

def massExpressionN6 : ℚ :=
  45047 / 1451520 -
  10633 / 11520 +
  6425 / 576 -
  12541 / 192 +
  7438673 / 34560 -
  3841271 / 8640 +
  9238 / 15 -
  266865 / 448 +
  14205227 / 34560 -
  14081573 / 69120 +
  830183 / 11520 -
  205189 / 11520 +
  61213 / 20736 -
  1169 / 3840 +
  17 / 1008 -
  1 / 2880

def chiSL6 : ℚ := massExpressionN6

def claim_1 : Prop :=
  massExpressionN6 = chiSL6 ∧ chiSL6 = 0

end Audit.A3267s5
