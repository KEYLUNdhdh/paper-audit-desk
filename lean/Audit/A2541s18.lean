import Mathlib

set_option autoImplicit false

namespace Audit.A2541s18

inductive Lit (α : Type) where
  | pos : α → Lit α
  | neg : α → Lit α

def negLit {α : Type} : Lit α → Lit α
  | Lit.pos x => Lit.neg x
  | Lit.neg x => Lit.pos x

abbrev Clause (α : Type) : Type := Finset (Lit α)

abbrev Formula (α : Type) : Type := Finset (Clause α)

def litTrue {α : Type} (tau : α → Option Bool) : Lit α → Prop
  | Lit.pos x => tau x = some true
  | Lit.neg x => tau x = some false

def satisfiesClause {α : Type} (tau : α → Option Bool) (C : Clause α) : Prop :=
  ∃ l ∈ C, litTrue tau l

def satisfiesFormula {α : Type} (tau : α → Option Bool) (F : Formula α) : Prop :=
  ∀ C ∈ F, satisfiesClause tau C

def satisfiable {α : Type} (F : Formula α) : Prop :=
  ∃ tau : α → Option Bool, satisfiesFormula tau F

def satisfiabilityEquivalent {α : Type} (F G : Formula α) : Prop :=
  (satisfiable F ∧ satisfiable G) ∨ (¬ satisfiable F ∧ ¬ satisfiable G)

def upStep {α : Type} (F G : Formula α) : Prop :=
  ∃ l : Lit α, ({l} : Clause α) ∈ F ∧ ∀ D : Clause α, D ∈ G ↔ ∃ C : Clause α, C ∈ F ∧ l ∉ C ∧ ∀ m : Lit α, m ∈ D ↔ (m ∈ C ∧ m ≠ negLit l)

inductive upReachable {α : Type} : Formula α → Formula α → Prop where
  | refl (F : Formula α) : upReachable F F
  | step {F G H : Formula α} : upReachable F G → upStep G H → upReachable F H

def isUpFixpoint {α : Type} (G : Formula α) : Prop :=
  ∀ l : Lit α, ({l} : Clause α) ∉ G

def unitPropagationResult {α : Type} (F G : Formula α) : Prop :=
  upReachable F G ∧ isUpFixpoint G

def claim_1 : Prop :=
  ∀ (α : Type) (F : Formula α),
    (∃ G : Formula α, unitPropagationResult F G) ∧
    (∀ G : Formula α, unitPropagationResult F G → satisfiabilityEquivalent F G)

end Audit.A2541s18
