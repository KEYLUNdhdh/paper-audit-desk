import Mathlib

set_option autoImplicit false

namespace Audit.A2541s20

abbrev BoolLit (α : Type) : Type := α × Bool
abbrev BoolClause (α : Type) : Type := Finset (BoolLit α)
abbrev BoolFormula (α : Type) : Type := Finset (BoolClause α)

def complLit {α : Type} (l : BoolLit α) : BoolLit α := (l.1, !l.2)

def litValue {α : Type} (τ : α → Option Bool) (l : BoolLit α) : Option Bool :=
  if l.2 then τ l.1 else (τ l.1).map fun b => !b

def SatisfiesClause {α : Type} (τ : α → Option Bool) (C : BoolClause α) : Prop :=
  ∃ l ∈ C, litValue τ l = some true

def SatisfiesFormula {α : Type} (τ : α → Option Bool) (F : BoolFormula α) : Prop :=
  ∀ C ∈ F, SatisfiesClause τ C

def SatisfiableF {α : Type} (F : BoolFormula α) : Prop :=
  ∃ τ : α → Option Bool, SatisfiesFormula τ F

def UnsatisfiableF {α : Type} (F : BoolFormula α) : Prop :=
  ¬ SatisfiableF F

def SatPreservingTransition {α : Type} (F G : BoolFormula α) : Prop :=
  UnsatisfiableF F ∨ (SatisfiableF F ∧ SatisfiableF G)

def propagateFormula {α : Type} [DecidableEq α] (l : BoolLit α) (F : BoolFormula α) : BoolFormula α :=
  (F.filter fun C => l ∉ C).image fun C => C.erase (complLit l)

inductive UpDerivesEmpty {α : Type} [DecidableEq α] : BoolFormula α → Prop
  | empty_mem {F : BoolFormula α} (h : (∅ : BoolClause α) ∈ F) : UpDerivesEmpty F
  | step {F : BoolFormula α} {l : BoolLit α} (h : ({l} : BoolClause α) ∈ F)
      (hup : UpDerivesEmpty (propagateFormula l F)) : UpDerivesEmpty F

def negUnits {α : Type} [DecidableEq α] (C : BoolClause α) : BoolFormula α :=
  C.image fun l => ({complLit l} : BoolClause α)

def HasRAT {α : Type} [DecidableEq α] (F : BoolFormula α) (C : BoolClause α) (p : BoolLit α) : Prop :=
  ∀ D ∈ F, complLit p ∈ D →
    UpDerivesEmpty (F ∪ negUnits (C ∪ (D.erase (complLit p))))

inductive DRATStep {α : Type} [DecidableEq α] : BoolFormula α → BoolFormula α → Prop
  | deleteStep {F G : BoolFormula α} (h : G ⊆ F) : DRATStep F G
  | addRatStep {F : BoolFormula α} {C : BoolClause α} {p : BoolLit α}
      (hp : p ∈ C) (hR : HasRAT F C p) : DRATStep F (insert C F)
  | addEmptyStep {F : BoolFormula α}
      (h : UpDerivesEmpty F) : DRATStep F (insert (∅ : BoolClause α) F)

inductive DRATReachable {α : Type} [DecidableEq α] : BoolFormula α → BoolFormula α → Prop
  | refl {F : BoolFormula α} : DRATReachable F F
  | step {F G H : BoolFormula α} (hstep : DRATStep F G)
      (hrest : DRATReachable G H) : DRATReachable F H

inductive SatChain {α : Type} : BoolFormula α → BoolFormula α → Prop
  | refl {F : BoolFormula α} : SatChain F F
  | step {F G H : BoolFormula α} (hstep : SatPreservingTransition F G)
      (hrest : SatChain G H) : SatChain F H

def IsDRATRefutation {α : Type} [DecidableEq α] (F G : BoolFormula α) : Prop :=
  DRATReachable F G ∧ (∅ : BoolClause α) ∈ G

def IsProofOfUnsatisfiability {α : Type} (F G : BoolFormula α) : Prop :=
  SatChain F G ∧ (∅ : BoolClause α) ∈ G

def claim_1 : Prop :=
  ∀ (α : Type) [DecidableEq α] (F G : BoolFormula α),
    IsDRATRefutation F G →
      IsProofOfUnsatisfiability F G ∧
      UnsatisfiableF F ∧
      (∀ F' G' : BoolFormula α, G' ⊆ F' → SatPreservingTransition F' G') ∧
      (∀ F' G' : BoolFormula α, DRATStep F' G' → SatPreservingTransition F' G')

end Audit.A2541s20
