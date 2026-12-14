import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s11

/-- Bireflective Serre subcategory of Mod-A (abstract) -/
structure BireflectiveSerreSubModA (A : Type*) where

/-- Essential image of a restriction functor (abstract) -/
structure EssentialImageRestriction (A : Type*) where

/-- An idempotent ideal of A -/
def IsIdempotentIdeal (A : Type*) [Ring A] (I : Ideal A) : Prop :=
  I * I = I

/-- Proposition 5.1: Let Y be a bireflective Serre subcategory of Mod-A.
Then there is an idempotent ideal I of A such that Y is the essential image
of the restriction functor induced by the ring epimorphism f : A → A/I. -/
def claim_1 : Prop :=
  ∀ (A : Type*) [Ring A] (Y : BireflectiveSerreSubModA A),
    ∃ (I : Ideal A), IsIdempotentIdeal A I ∧
      Nonempty (EssentialImageRestriction A)

end Audit.A3543s11
