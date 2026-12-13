import Mathlib

set_option autoImplicit false

namespace Audit.A3041s1

def letterVal {k : Nat} (a : Fin k ⊕ Fin k) : FreeGroup (Fin k) :=
  match a with
  | Sum.inl j => FreeGroup.of j
  | Sum.inr j => (FreeGroup.of j)⁻¹

def wordEval {k t : Nat} (w : Fin t → Fin k ⊕ Fin k) : FreeGroup (Fin k) :=
  ((List.finRange t).map (fun i => letterVal (w i))).prod

def cptZeroWord {k t : Nat} (w : Fin t → Fin k ⊕ Fin k) : Prop :=
  wordEval w = 1

def reducesToOne {k t : Nat} (w : Fin t → Fin k ⊕ Fin k) : Prop :=
  wordEval w = 1

noncomputable def cptZeroCard (k t : Nat) : Nat :=
  Nat.card { w : Fin t → Fin k ⊕ Fin k // cptZeroWord w }

noncomputable def reducesToOneCard (k t : Nat) : Nat :=
  Nat.card { w : Fin t → Fin k ⊕ Fin k // reducesToOne w }

def claim_1 : Prop :=
  ∀ d k : Nat, d = 2 * k → 3 ≤ d →
    Filter.limsup (fun t : Nat => (cptZeroCard k t : ℝ) ^ ((1 : ℝ) / (t : ℝ))) Filter.atTop =
      Filter.limsup (fun t : Nat => (reducesToOneCard k t : ℝ) ^ ((1 : ℝ) / (t : ℝ))) Filter.atTop ∧
    Filter.limsup (fun t : Nat => (reducesToOneCard k t : ℝ) ^ ((1 : ℝ) / (t : ℝ))) Filter.atTop =
      2 * Real.sqrt (2 * (k : ℝ) - 1)

end Audit.A3041s1
