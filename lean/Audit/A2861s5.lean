import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2861s5

def tensorMemPred : ∀ (k : Nat) {I : Fin k → Type} (P : ∀ s, Set (I s) → Prop) (X : Set (∀ s, I s)), Prop
  | 0, _, _, X => ∃ x, x ∈ X
  | (n + 1), I, P, X => P ⟨0, Nat.zero_lt_succ n⟩ {i | tensorMemPred n (fun s => P s.succ) {y | Fin.cons i y ∈ X}}

def pseudoMemPred : ∀ (k : Nat) (P : Fin k → Set ℕ → Prop) (A : Set ℕ), Prop
  | 0, _, A => 0 ∈ A
  | (n + 1), P, A => P ⟨0, Nat.zero_lt_succ n⟩ {t | pseudoMemPred n (fun s => P s.succ) {m | m + t ∈ A}}

def claim_1 : Prop :=
  ∀ (k : Nat) (U : Fin k → Ultrafilter ℕ) (A : Set ℕ),
    pseudoMemPred k (fun s B => B ∈ U s) A ↔
      tensorMemPred k (fun s B => B ∈ U s) ((fun x => ∑ s, x s) ⁻¹' A)

end Audit.A2861s5
