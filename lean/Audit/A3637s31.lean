import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s31

structure WreathProduct where
  Carrier : Type
  group : Group Carrier
  hasFiniteAsymptoticDimension : Prop
  containsInfiniteRankAbelianSubgroup : Prop

structure IntMatrixRealization where
  wreath : WreathProduct
  embeddedInSL2LaurentPolynomialRing : Prop
  matrixForm : Prop
  isomorphicToZSemidirectZ : Prop

structure ModularMatrixRealization (p : ℕ) where
  wreath : WreathProduct
  embeddedInSL2ModularLaurentPolynomialRing : Prop
  hasFiniteAsymptoticDimension : Prop

structure ModularWreathExtension (p : ℕ) where
  quotient : WreathProduct
  kernel : WreathProduct
  quotientIsInfiniteCyclic : Prop
  kernelIsDirectSumOfCyclicGroups : Prop
  quotientHasFiniteAsymptoticDimension : Prop
  kernelHasFiniteAsymptoticDimension : Prop

def claim_1 : Prop :=
  ∃ z : WreathProduct,
    ∃ r : IntMatrixRealization,
      r.wreath = z ∧
      r.embeddedInSL2LaurentPolynomialRing ∧
      r.matrixForm ∧
      r.isomorphicToZSemidirectZ ∧
      ¬ z.hasFiniteAsymptoticDimension ∧
      z.containsInfiniteRankAbelianSubgroup ∧
      (∀ p : ℕ, p.Prime →
        ∃ s : ModularMatrixRealization p,
          s.embeddedInSL2ModularLaurentPolynomialRing ∧
          s.hasFiniteAsymptoticDimension) ∧
      (∀ p : ℕ, p.Prime →
        ∃ e : ModularWreathExtension p,
          e.quotientIsInfiniteCyclic ∧
          e.kernelIsDirectSumOfCyclicGroups ∧
          e.quotientHasFiniteAsymptoticDimension ∧
          e.kernelHasFiniteAsymptoticDimension)

end Audit.A3637s31
