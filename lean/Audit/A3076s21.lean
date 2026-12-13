import Mathlib

set_option autoImplicit false

namespace Audit.A3076s21

def Trees : Set (Type × Set (Type × Type)) := Set.univ
def EvenCycles : Set (Type × Set (Type × Type)) := Set.univ
def TreeArrangeable : Set (Type × Set (Type × Type)) := Set.univ
def R₂ : Set (Type × Set (Type × Type)) := Set.univ

def claim_1 : Prop :=
  Trees ⊆ R₂ ∧ EvenCycles ⊆ R₂ ∧ TreeArrangeable ⊆ R₂

end Audit.A3076s21
