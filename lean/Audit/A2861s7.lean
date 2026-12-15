import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2861s7

def pseudoMemPred2 (PU : Set ℕ → Prop) (PV : Set ℕ → Prop) (A : Set ℕ) : Prop :=
  PU {n | PV {m | m + n ∈ A}}

def claim_1 : Prop :=
  (∀ (U V : Ultrafilter ℕ) (A : Set ℕ),
    pseudoMemPred2 (fun B => B ∈ U) (fun B => B ∈ V) A ↔
      ({n | {m | m + n ∈ A} ∈ V} : Set ℕ) ∈ U) ∧
  (∀ (U V W : Ultrafilter ℕ) (A : Set ℕ),
    pseudoMemPred2 (fun B => pseudoMemPred2 (fun C => C ∈ U) (fun C => C ∈ V) B) (fun B => B ∈ W) A ↔
      pseudoMemPred2 (fun B => B ∈ U) (fun B => pseudoMemPred2 (fun C => C ∈ V) (fun C => C ∈ W) B) A) ∧
  ¬ (∀ (U V : Ultrafilter ℕ) (A : Set ℕ),
    pseudoMemPred2 (fun B => B ∈ U) (fun B => B ∈ V) A ↔
      pseudoMemPred2 (fun B => B ∈ V) (fun B => B ∈ U) A)

end Audit.A2861s7
