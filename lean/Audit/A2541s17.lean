import Mathlib

set_option autoImplicit false

namespace Audit.A2541s17

inductive Lit (V : Type) : Type
  | pos (v : V) : Lit V
  | neg (v : V) : Lit V
deriving DecidableEq

def negLit {V : Type} (l : Lit V) : Lit V :=
  match l with
  | Lit.pos v => Lit.neg v
  | Lit.neg v => Lit.pos v

def varOf {V : Type} (l : Lit V) : V :=
  match l with
  | Lit.pos v => v
  | Lit.neg v => v

abbrev Clause (V : Type) [DecidableEq V] : Type := Finset (Lit V)

abbrev Formula (V : Type) [DecidableEq V] : Type := Finset (Clause V)

def ConsistentAssignment {V : Type} (τ : Lit V → Option Bool) : Prop :=
  ∀ (v : V) (value : Bool),
    τ (Lit.pos v) = some value ↔ τ (Lit.neg v) = some (Bool.not value)

def SatisfiesClause {V : Type} [DecidableEq V] (τ : Lit V → Option Bool) (C : Clause V) : Prop :=
  ∃ l ∈ C, τ l = some true

def SatisfiesFormula {V : Type} [DecidableEq V] (τ : Lit V → Option Bool) (F : Formula V) : Prop :=
  ∀ C ∈ F, SatisfiesClause τ C

def SatisfiableFormula {V : Type} [DecidableEq V] (F : Formula V) : Prop :=
  ∃ τ : Lit V → Option Bool, ConsistentAssignment τ ∧ SatisfiesFormula τ F

def SatPreserving {V : Type} [DecidableEq V] (F F' : Formula V) : Prop :=
  ¬ SatisfiableFormula F ∨ (SatisfiableFormula F ∧ SatisfiableFormula F')

def UnsatPreserving {V : Type} [DecidableEq V] (F F' : Formula V) : Prop :=
  SatisfiableFormula F ∨ (¬ SatisfiableFormula F ∧ ¬ SatisfiableFormula F')

def SatisfiabilityEquivalent {V : Type} [DecidableEq V] (F F' : Formula V) : Prop :=
  SatPreserving F F' ∧ UnsatPreserving F F'

def extendedFormula {V : Type} [DecidableEq V] (F : Formula V) (x : V) (a b : Lit V) : Formula V :=
  F ∪ { {Lit.pos x, negLit a, negLit b}, {negLit (Lit.pos x), a}, {negLit (Lit.pos x), b} }

def IsNewVariable {V : Type} [DecidableEq V] (F : Formula V) (x : V) : Prop :=
  ∀ C ∈ F, ∀ l ∈ C, varOf l ≠ x

def LitOccursInFormula {V : Type} [DecidableEq V] (F : Formula V) (a : Lit V) : Prop :=
  ∃ C ∈ F, a ∈ C

def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Formula V) (x : V) (a b : Lit V),
    IsNewVariable F x →
    LitOccursInFormula F a →
    LitOccursInFormula F b →
    SatisfiabilityEquivalent F (extendedFormula F x a b)

end Audit.A2541s17
