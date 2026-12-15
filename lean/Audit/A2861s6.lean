import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2861s6

def tensorMemPred2 {I J : Type} (PU : Set I → Prop) (PV : Set J → Prop) (X : Set (I × J)) : Prop :=
  PU {i | PV {j | (i, j) ∈ X}}

def claim_1 : Prop :=
  (∀ (I J : Type) (U : Ultrafilter I) (V : Ultrafilter J) (X : Set (I × J)),
    tensorMemPred2 (fun A => A ∈ U) (fun A => A ∈ V) X ↔
      ({i | {j | (i, j) ∈ X} ∈ V} : Set I) ∈ U) ∧
  (∀ (I J K : Type) (U : Ultrafilter I) (V : Ultrafilter J) (W : Ultrafilter K) (X : Set ((I × J) × K)),
    tensorMemPred2 (fun A => tensorMemPred2 (fun B => B ∈ U) (fun B => B ∈ V) A) (fun A => A ∈ W) X ↔
      tensorMemPred2 (fun A => A ∈ U)
        (fun A => tensorMemPred2 (fun B => B ∈ V) (fun B => B ∈ W) A)
        {p : I × (J × K) | ((p.1, p.2.1), p.2.2) ∈ X}) ∧
  ¬ (∀ (I J : Type) (U : Ultrafilter I) (V : Ultrafilter J) (X : Set (I × J)),
    tensorMemPred2 (fun A => A ∈ U) (fun A => A ∈ V) X ↔
      tensorMemPred2 (fun A => A ∈ V) (fun A => A ∈ U) (Prod.swap ⁻¹' X))

end Audit.A2861s6
