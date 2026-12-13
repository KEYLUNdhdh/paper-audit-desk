import Mathlib

set_option autoImplicit false

namespace Audit.A2686s3

structure HermitianUnital where
  q : Nat
  q_ge_two : 2 ≤ q
  Point : Type
  Line : Type
  incident : Point → Line → Prop
  pointCount : Nat
  pointCount_eq : pointCount = q ^ 3 + 1
  intersectionSize : Line → Nat
  intersectionSize_eq : ∀ L : Line,
    intersectionSize L = 1 ∨ intersectionSize L = q + 1

def ContainsONan (H : HermitianUnital) : Prop :=
  ∃ l0 l1 l2 l3 : H.Line,
    ∃ p01 p02 p03 p12 p13 p23 : H.Point,
      (∀ p : H.Point, H.incident p l0 ↔ p = p01 ∨ p = p02 ∨ p = p03) ∧
      (∀ p : H.Point, H.incident p l1 ↔ p = p01 ∨ p = p12 ∨ p = p13) ∧
      (∀ p : H.Point, H.incident p l2 ↔ p = p02 ∨ p = p12 ∨ p = p23) ∧
      (∀ p : H.Point, H.incident p l3 ↔ p = p03 ∨ p = p13 ∨ p = p23)

def claim_1 : Prop :=
  ∀ H : HermitianUnital, ¬ ContainsONan H

end Audit.A2686s3
