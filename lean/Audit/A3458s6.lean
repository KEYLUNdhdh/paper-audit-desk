import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3458s6

def IsSUnit {K : Type*} [Field K] [Algebra ℚ K]
    (S : Finset (Ideal (NumberField.RingOfIntegers K))) (α : K) : Prop :=
  α ≠ 0 ∧ ∃ a b : NumberField.RingOfIntegers K, a ≠ 0 ∧ b ≠ 0 ∧
    IsCoprime (Ideal.span {a}) (Ideal.span {b}) ∧ α = (a : K) / (b : K) ∧
    ∀ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime → P ∉ S → a ∉ P ∧ b ∉ P

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] [Algebra ℚ K] [CharZero K] [FiniteDimensional ℚ K]
    (S : Finset (Ideal (NumberField.RingOfIntegers K))),
    (∀ P ∈ S, P.IsPrime) →
    ∃ H : Subgroup Kˣ,
      (∀ u : Kˣ, u ∈ H ↔ IsSUnit S (u : K)) ∧
      (∀ x y : H, x * y = y * x) ∧
      H.FG

end Audit.A3458s6
