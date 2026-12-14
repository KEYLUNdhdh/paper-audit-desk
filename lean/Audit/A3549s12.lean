import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s12

variable {R : Type} [CommRing R] {I : Ideal R}

def RegularElement (A : Type) [CommRing A] (a : A) : Prop :=
  a ≠ 0 ∧ ∀ b : A, a * b = 0 → b = 0

structure JoinIntegralSetting (R : Type) [CommRing R] (I : Ideal R) where
  joinCarrier : Type
  joinRing : CommRing joinCarrier
  triangleCarrier : Type
  triangleRing : CommRing triangleCarrier
  totalCarrier : Type
  totalRing : CommRing totalCarrier
  totalJoinCarrier : Type
  totalProductCarrier : Type
  rInTotal : R → totalCarrier
  iInTotal : I → totalCarrier
  triangleInTotal : triangleCarrier → totalCarrier
  joinInTotal : joinCarrier → totalCarrier
  iProper : I ≠ ⊤
  iNonzero : I ≠ ⊥
  iInsideTotal : ∀ i : I, iInTotal i = rInTotal (i : R)
  integralClosureR : Set totalCarrier
  completeIntegralClosureR : Set totalCarrier
  integralClosureTriangle : Set totalCarrier
  integralClosureJoin : Set totalCarrier
  completeIntegralClosureJoin : Set totalCarrier
  completeIntegralClosureProduct : Set totalCarrier
  dimensionR : Nat
  dimensionJoin : Nat
  rNoetherian : Prop
  joinNoetherian : Prop
  regularElementInI : Prop

def claim_1 : Prop :=
  ∀ (s : JoinIntegralSetting R I),
    s.dimensionJoin = s.dimensionR ∧
    (s.rNoetherian ↔ s.joinNoetherian) ∧
    s.integralClosureTriangle = s.integralClosureJoin ∧
    (s.regularElementInI →
      s.totalJoinCarrier = s.totalProductCarrier ∧
      s.completeIntegralClosureJoin = s.completeIntegralClosureProduct)

end Audit.A3549s12
