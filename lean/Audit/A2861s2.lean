import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2861s2

def tensorMemPred : ∀ (k : Nat) {I : Fin k → Type} (P : ∀ s, Set (I s) → Prop) (X : Set (∀ s, I s)), Prop
  | 0, _, _, X => ∃ x, x ∈ X
  | (n + 1), I, P, X => P ⟨0, Nat.zero_lt_succ n⟩ {i | tensorMemPred n (fun s => P s.succ) {y | Fin.cons i y ∈ X}}

def claim_1 : Prop :=
  ∀ (k : Nat) (I J : Fin k → Type) (U : ∀ s, Ultrafilter (I s)) (f : ∀ s, I s → J s) (X : Set (∀ s, J s)),
    tensorMemPred k (fun s A => f s ⁻¹' A ∈ U s) X ↔
      tensorMemPred k (fun s A => A ∈ U s) ((fun x s => f s (x s)) ⁻¹' X)

end Audit.A2861s2
