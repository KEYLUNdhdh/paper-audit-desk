import Mathlib

set_option autoImplicit false

namespace Audit.A2565s17

inductive Lit where
  | pos : Nat → Lit
  | neg : Nat → Lit
deriving DecidableEq

abbrev CNFClause := Finset Lit

abbrev CNFFormula := List CNFClause

def litVar (l : Lit) : Nat :=
  match l with
  | Lit.pos v => v
  | Lit.neg v => v

def negLit (l : Lit) : Lit :=
  match l with
  | Lit.pos v => Lit.neg v
  | Lit.neg v => Lit.pos v

def litValue (tau : Nat → Option Bool) (l : Lit) : Option Bool :=
  match l with
  | Lit.pos v => tau v
  | Lit.neg v => Option.map (fun b => !b) (tau v)

def clauseSatisfiedBy (tau : Nat → Option Bool) (C : CNFClause) : Prop :=
  ∃ l ∈ C, litValue tau l = some true

def formulaSatisfiedBy (tau : Nat → Option Bool) (F : CNFFormula) : Prop :=
  ∀ C ∈ F, clauseSatisfiedBy tau C

def FormulaSatisfiable (F : CNFFormula) : Prop :=
  ∃ tau : Nat → Option Bool, formulaSatisfiedBy tau F

def SatisfiabilityEquivalent (F G : CNFFormula) : Prop :=
  (FormulaSatisfiable F ∧ FormulaSatisfiable G) ∨
    (¬ FormulaSatisfiable F ∧ ¬ FormulaSatisfiable G)

def varOccursInFormula (x : Nat) (F : CNFFormula) : Prop :=
  ∃ C ∈ F, ∃ l ∈ C, litVar l = x

def literalInFormula (l : Lit) (F : CNFFormula) : Prop :=
  ∃ C ∈ F, l ∈ C

def extendedFormula (F : CNFFormula) (x : Nat) (a b : Lit) : CNFFormula :=
  F ++ [{Lit.pos x, negLit a, negLit b}, {negLit (Lit.pos x), a}, {negLit (Lit.pos x), b}]

def claim_1 : Prop :=
  ∀ (F : CNFFormula) (x : Nat) (a b : Lit),
    (¬ varOccursInFormula x F) →
    literalInFormula a F →
    literalInFormula b F →
    SatisfiabilityEquivalent F (extendedFormula F x a b)

end Audit.A2565s17
