import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3458s6

def IsSUnit {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (S : Finset (Ideal (NumberField.RingOfIntegers K))) (a : Kˣ) : Prop :=
  ∃ x y : NumberField.RingOfIntegers K,
    x ≠ 0 ∧ y ≠ 0 ∧ (a : K) = (x : K) / (y : K) ∧
      (∀ P : Ideal (NumberField.RingOfIntegers K),
        P.IsPrime → P ∉ S → x ∉ P) ∧
      (∀ P : Ideal (NumberField.RingOfIntegers K),
        P.IsPrime → P ∉ S → y ∉ P)

def sUnits {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (S : Finset (Ideal (NumberField.RingOfIntegers K))) : Set Kˣ :=
  {a | IsSUnit S a}

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (S : Finset (Ideal (NumberField.RingOfIntegers K))),
    (∀ P ∈ S, P.IsPrime) →
    ∃ generators : Finset Kˣ,
      sUnits S = ↑(Subgroup.closure (↑generators : Set Kˣ))

end Audit.A3458s6
