import Mathlib

set_option autoImplicit false

namespace Audit.A2573s17

abbrev Literal (V : Type) := V × Bool

abbrev Clause (V : Type) [DecidableEq V] := Finset (Literal V)

abbrev Formula (V : Type) [DecidableEq V] := Finset (Clause V)

abbrev Assignment (V : Type) := Literal V → Option Bool

def complLit {V : Type} (l : Literal V) : Literal V :=
  (l.1, !l.2)

def posLit {V : Type} (x : V) : Literal V :=
  (x, true)

def negLit {V : Type} (x : V) : Literal V :=
  (x, false)

def IsAssignment {V : Type} [DecidableEq V] (t : Assignment V) : Prop :=
  (∃ S : Finset (Literal V), ∀ l : Literal V, t l ≠ none → l ∈ S) ∧
    ∀ (x : V) (v : Bool), t (posLit x) = some v ↔ t (negLit x) = some (!v)

def ClauseSatisfied {V : Type} [DecidableEq V] (t : Assignment V) (C : Clause V) : Prop :=
  ∃ l ∈ C, t l = some true

def FormulaSatisfied {V : Type} [DecidableEq V] (t : Assignment V) (F : Formula V) : Prop :=
  ∀ C ∈ F, ClauseSatisfied t C

def SatisfiableFormula {V : Type} [DecidableEq V] (F : Formula V) : Prop :=
  ∃ t : Assignment V, IsAssignment t ∧ FormulaSatisfied t F

def SatisfiabilityEquivalent {V : Type} [DecidableEq V] (F G : Formula V) : Prop :=
  (SatisfiableFormula F ∧ SatisfiableFormula G) ∨
    (¬ SatisfiableFormula F ∧ ¬ SatisfiableFormula G)

def NewVariable {V : Type} [DecidableEq V] (F : Formula V) (x : V) : Prop :=
  ∀ C ∈ F, ∀ l ∈ C, l.1 ≠ x

def LiteralInFormula {V : Type} [DecidableEq V] (F : Formula V) (l : Literal V) : Prop :=
  ∃ C ∈ F, l ∈ C

def ExtendedResolutionClauses {V : Type} [DecidableEq V] (x : V) (a b : Literal V) :
    Finset (Clause V) :=
  { {posLit x, complLit a, complLit b}, {negLit x, a}, {negLit x, b} }

def ExtendedFormula {V : Type} [DecidableEq V] (F : Formula V) (x : V)
    (a b : Literal V) : Formula V :=
  F ∪ ExtendedResolutionClauses x a b

inductive IteratedExtension {V : Type} [DecidableEq V] : Formula V → Formula V → Prop where
  | refl (F : Formula V) : IteratedExtension F F
  | step (F G : Formula V) (x : V) (a b : Literal V)
      (hFG : IteratedExtension F G)
      (hx : NewVariable G x)
      (ha : LiteralInFormula G a)
      (hb : LiteralInFormula G b) :
      IteratedExtension F (ExtendedFormula G x a b)

def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Formula V) (x : V) (a b : Literal V),
    NewVariable F x → LiteralInFormula F a → LiteralInFormula F b →
    SatisfiabilityEquivalent F (ExtendedFormula F x a b) ∧
    ∀ G : Formula V, IteratedExtension F G → SatisfiabilityEquivalent F G

end Audit.A2573s17
