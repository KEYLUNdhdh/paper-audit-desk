import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s26

structure BinaryLinearSubspaceCode (n : ℕ) where
  S : Type
  decidableEq : DecidableEq S
  code : Finset S
  addition : S → S → S
  zero : S
  dimension : S → ℕ
  meet : S → S → S
  intersection_card : ∀ X Y : S, (code.filter (fun Z => Z = X ∨ Z = Y)).card = 2 ^ dimension (meet X Y)
  code_nonempty : code.Nonempty
  zero_mem : zero ∈ code
  addition_mem : ∀ X Y : S, X ∈ code → Y ∈ code → addition X Y ∈ code
  addition_comm : ∀ X Y : S, addition X Y = addition Y X
  addition_zero : ∀ X : S, addition X zero = X
  zero_addition : ∀ X : S, addition zero X = X
  addition_assoc : ∀ X Y Z : S, addition (addition X Y) Z = addition X (addition Y Z)
  involution : ∀ X : S, addition X X = zero
  distance_translation_invariant : ∀ X Y Z : S,
    dimension X + dimension Y - 2 * dimension (meet X Y) =
    dimension (addition X Z) + dimension (addition Y Z) -
      2 * dimension (meet (addition X Z) (addition Y Z))

def claim_1 : Prop :=
  ∀ (n : ℕ) (C : BinaryLinearSubspaceCode n),
    C.code.card ≤ 2 ^ n

end Audit.A3914s26
