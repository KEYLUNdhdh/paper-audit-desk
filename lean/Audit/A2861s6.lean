import Mathlib

set_option autoImplicit false

namespace Audit.A2861s6

def tensorPred {α β : Type*} (PA : Set α → Prop) (PB : Set β → Prop) (X : Set (α × β)) : Prop :=
  PA {a | PB {b | (a, b) ∈ X}}

def claim_1 : Prop :=
  (∀ {I J : Type*} (U : Ultrafilter I) (V : Ultrafilter J) (X : Set (I × J)),
    tensorPred (fun S => S ∈ U) (fun S => S ∈ V) X ↔
      {i | {j | (i, j) ∈ X} ∈ V} ∈ U) ∧
  (∀ {I J K : Type*} (U : Ultrafilter I) (V : Ultrafilter J) (W : Ultrafilter K)
      (Z : Set ((I × J) × K)),
    tensorPred (tensorPred (fun S => S ∈ U) (fun S => S ∈ V))
        (fun S => S ∈ W) Z ↔
      tensorPred (fun S => S ∈ U)
        (tensorPred (fun S => S ∈ V) (fun S => S ∈ W))
        {p | ((p.1, p.2.1), p.2.2) ∈ Z}) ∧
  (¬ ∀ (U V : Ultrafilter ℕ) (X : Set (ℕ × ℕ)),
    tensorPred (fun S => S ∈ U) (fun S => S ∈ V) X ↔
      tensorPred (fun S => S ∈ V) (fun S => S ∈ U) (Prod.swap ⁻¹' X))

end Audit.A2861s6
