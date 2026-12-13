import Mathlib

set_option autoImplicit false

namespace Audit.A2565s19

inductive Lit where
| pos (v : Nat) : Lit
| neg (v : Nat) : Lit
deriving DecidableEq

def negLit (l : Lit) : Lit :=
  match l with
  | .pos v => .neg v
  | .neg v => .pos v

def varOf (l : Lit) : Nat :=
  match l with
  | .pos v => v
  | .neg v => v

abbrev Clause := Finset Lit
abbrev Formula := Finset Clause
abbrev PAssign := Nat -> Option Bool

def litTrue (t : PAssign) (l : Lit) : Prop :=
  match l with
  | .pos v => t v = some true
  | .neg v => t v = some false

def clauseSat (t : PAssign) (C : Clause) : Prop :=
  ∃ l ∈ C, litTrue t l

def formulaSat (t : PAssign) (F : Formula) : Prop :=
  ∀ C ∈ F, clauseSat t C

def Satisfiable (F : Formula) : Prop :=
  ∃ t : PAssign, formulaSat t F

def SatPreserving (F F' : Formula) : Prop :=
  (¬ Satisfiable F) ∨ (Satisfiable F ∧ Satisfiable F')

inductive Forces (F : Formula) : Lit -> Prop
| unit {l : Lit} (h : ({l} : Clause) ∈ F) : Forces F l
| step {D : Clause} {l : Lit} (hD : D ∈ F) (hl : l ∈ D)
    (h : ∀ m ∈ D, m ≠ l -> Forces F (negLit m)) : Forces F l

def UpConflicts (F : Formula) : Prop :=
  (∃ D ∈ F, ∀ m ∈ D, Forces F (negLit m)) ∨
    ∃ l, Forces F l ∧ Forces F (negLit l)

def negUnits (C : Clause) : Formula :=
  C.image fun l => {negLit l}

def AsymTaut (F : Formula) (C : Clause) : Prop :=
  UpConflicts (F ∪ negUnits C)

def HasRAT (F : Formula) (C : Clause) (x : Lit) : Prop :=
  x ∈ C ∧ ∀ D ∈ F, negLit x ∈ D ->
    UpConflicts (F ∪ negUnits (C ∪ D.erase (negLit x)))

def occursLit (F : Formula) (l : Lit) : Prop :=
  ∃ C ∈ F, l ∈ C

def varOccurs (F : Formula) (v : Nat) : Prop :=
  ∃ C ∈ F, ∃ l ∈ C, varOf l = v

def extClause1 (v : Nat) (a b : Lit) : Clause :=
  {Lit.pos v, negLit a, negLit b}

def extClause2 (v : Nat) (a : Lit) : Clause :=
  {Lit.neg v, a}

def extClause3 (v : Nat) (b : Lit) : Clause :=
  {Lit.neg v, b}

def claim_1 : Prop :=
  (∀ (F : Formula) (C : Clause) (x : Lit),
    HasRAT F C x -> SatPreserving F (insert C F)) ∧
  (∀ (F : Formula) (C : Clause), C.Nonempty -> AsymTaut F C ->
    ∀ x ∈ C, HasRAT F C x) ∧
  (∀ (F : Formula) (a b : Lit) (v : Nat),
    occursLit F a -> occursLit F b -> ¬ varOccurs F v ->
    HasRAT F (extClause1 v a b) (Lit.pos v) ∧
    HasRAT (insert (extClause1 v a b) F) (extClause2 v a) (Lit.neg v) ∧
    HasRAT (insert (extClause2 v a) (insert (extClause1 v a b) F))
      (extClause3 v b) (Lit.neg v))

end Audit.A2565s19
