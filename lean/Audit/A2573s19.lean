import Mathlib

set_option autoImplicit false

namespace Audit.A2573s19

abbrev Lit (α : Type) := α × Bool

abbrev ClauseOf (α : Type) := Finset (Lit α)

def negLit {α : Type} (l : Lit α) : Lit α :=
  (l.1, !l.2)

def UpStep {α : Type} [DecidableEq α] (F G : Set (ClauseOf α)) : Prop :=
  ∃ l : Lit α, ({l} : ClauseOf α) ∈ F ∧
    G = { D | ∃ E ∈ F, l ∉ E ∧ D = E \ {negLit l} }

def UpConflict {α : Type} [DecidableEq α] (F : Set (ClauseOf α)) : Prop :=
  ∃ G : Set (ClauseOf α),
    Relation.ReflTransGen (fun F G : Set (ClauseOf α) => UpStep F G) F G ∧
    ((∅ : ClauseOf α) ∈ G ∨
      ∃ l : Lit α, ({l} : ClauseOf α) ∈ G ∧ ({negLit l} : ClauseOf α) ∈ G)

def NegClauseUnits {α : Type} [DecidableEq α] (C : ClauseOf α) : Set (ClauseOf α) :=
  { D | ∃ l ∈ C, D = {negLit l} }

def AsymTaut {α : Type} [DecidableEq α] (F : Set (ClauseOf α)) (C : ClauseOf α) : Prop :=
  UpConflict (F ∪ NegClauseUnits C)

def HasRAT {α : Type} [DecidableEq α] (F : Set (ClauseOf α)) (C : ClauseOf α) (x : Lit α) : Prop :=
  x ∈ C ∧ ∀ D ∈ F, negLit x ∈ D →
    UpConflict (F ∪ NegClauseUnits (C ∪ (D \ {negLit x})))

def litEval {α : Type} (τ : α → Bool) (l : Lit α) : Bool :=
  if l.2 then τ l.1 else !τ l.1

def SatisfiesClause {α : Type} (τ : α → Bool) (C : ClauseOf α) : Prop :=
  ∃ l ∈ C, litEval τ l = true

def SatisfiesFormula {α : Type} (τ : α → Bool) (F : Set (ClauseOf α)) : Prop :=
  ∀ C ∈ F, SatisfiesClause τ C

def Satisfiable {α : Type} (F : Set (ClauseOf α)) : Prop :=
  ∃ τ : α → Bool, SatisfiesFormula τ F

def SatPreserving {α : Type} (F G : Set (ClauseOf α)) : Prop :=
  ¬ Satisfiable F ∨ (Satisfiable F ∧ Satisfiable G)

def ExtClause1 {α : Type} [DecidableEq α] (v : α) (a b : Lit α) : ClauseOf α :=
  {(v, true), negLit a, negLit b}

def ExtClause2 {α : Type} [DecidableEq α] (v : α) (a : Lit α) : ClauseOf α :=
  {(v, false), a}

def ExtClause3 {α : Type} [DecidableEq α] (v : α) (b : Lit α) : ClauseOf α :=
  {(v, false), b}

def claim_1 : Prop :=
  (∀ (α : Type) [DecidableEq α] (F : Set (ClauseOf α)) (C : ClauseOf α) (x : Lit α),
    x ∈ C →
    (HasRAT F C x ↔
      ∀ D ∈ F, negLit x ∈ D →
        UpConflict (F ∪ NegClauseUnits (C ∪ (D \ {negLit x}))))) ∧
  (∀ (α : Type) [DecidableEq α] (F : Set (ClauseOf α)) (C : ClauseOf α) (x : Lit α),
    x ∈ C → HasRAT F C x → SatPreserving F (insert C F)) ∧
  (∀ (α : Type) [DecidableEq α] (F : Set (ClauseOf α)) (C : ClauseOf α) (x : Lit α),
    C.Nonempty → AsymTaut F C → x ∈ C → HasRAT F C x) ∧
  (∀ (α : Type) [DecidableEq α] (F : Set (ClauseOf α)) (v : α) (a b : Lit α),
    (∀ D ∈ F, ∀ l ∈ D, l.1 ≠ v) →
    (∃ D ∈ F, a ∈ D) → (∃ D ∈ F, b ∈ D) →
    HasRAT F (ExtClause1 v a b) (v, true) ∧
    HasRAT F (ExtClause2 v a) (v, false) ∧
    HasRAT F (ExtClause3 v b) (v, false))

end Audit.A2573s19
