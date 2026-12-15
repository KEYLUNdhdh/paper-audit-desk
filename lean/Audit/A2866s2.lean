import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2866s2

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [LinearOrder V]
    (E : V → V → Prop) [DecidableRel E]
    (symm_E : ∀ u v, E u v ↔ E v u)
    (R : Finset V) (hR : R.Nonempty)
    (cliqueR : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → E u v),
    let lastR : V := R.max' hR
    let ΓR := Finset.filter (fun w => ∀ v ∈ R, E v w) Finset.univ
    let P := Finset.filter (fun w => lastR < w) ΓR
    let X := Finset.filter (fun w => ¬(lastR < w)) ΓR
    P ∪ X = ΓR ∧ Disjoint P X

end Audit.A2866s2
