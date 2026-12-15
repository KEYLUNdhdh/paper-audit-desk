import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s10

def finiteField (F : Type) : Prop :=
  Nonempty (Field F) ∧ Nonempty (Fintype F)

def fieldExtensionOfDegree (F E : Type) (l : Nat) : Prop :=
  ∃ d : Nat, d = l

def claim_1 : Prop :=
  ∀ (F E : Type) [Field F] [Fintype F] [Field E]
    (m n : Nat) (A : Matrix (Fin m) (Fin n) E) (l : Nat)
    (hF : finiteField F)
    (hE : fieldExtensionOfDegree F E l)
    (rowSpaceDim : Nat)
    (columnSpanDim : Fin n → Nat)
    (restrictionDim : Finset (Fin n) → Nat),
    rowSpaceDim ≤ ∑ j : Fin n, columnSpanDim j →
    (rowSpaceDim = ∑ j : Fin n, columnSpanDim j →
      ∀ J : Finset (Fin n),
        restrictionDim J = ∑ j ∈ J, columnSpanDim j)

end Audit.A3416s10
