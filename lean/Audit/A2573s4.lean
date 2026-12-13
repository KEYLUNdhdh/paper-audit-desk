import Mathlib

set_option autoImplicit false

namespace Audit.A2573s4

inductive Lit (α : Type) where
| pos (a : α) : Lit α
| neg (a : α) : Lit α

def negLit {α : Type} : Lit α → Lit α
| .pos a => .neg a
| .neg a => .pos a

abbrev Clause (α : Type) := Set (Lit α)

abbrev Formula (α : Type) := Set (Clause α)

def LitInFormula {α : Type} (F : Formula α) (l : Lit α) : Prop :=
  ({l} : Clause α) ∈ F

def Coherent {α : Type} (τ : Lit α → Option Bool) : Prop :=
  ∀ a : α, ∀ v : Bool, τ (Lit.pos a) = some v ↔ τ (Lit.neg a) = some (!v)

def SatisfiesClause {α : Type} (τ : Lit α → Option Bool) (C : Clause α) : Prop :=
  ∃ l ∈ C, τ l = some true

def SatisfiesFormula {α : Type} (τ : Lit α → Option Bool) (F : Formula α) : Prop :=
  ∀ C ∈ F, SatisfiesClause τ C

def Satisfiable {α : Type} (F : Formula α) : Prop :=
  ∃ τ : Lit α → Option Bool, Coherent τ ∧ SatisfiesFormula τ F

def Entails {α : Type} (F : Formula α) (C : Clause α) : Prop :=
  ∀ τ : Lit α → Option Bool, Coherent τ → SatisfiesFormula τ F → SatisfiesClause τ C

def SatPreserving {α : Type} (F F' : Formula α) : Prop :=
  ¬ Satisfiable F ∨ (Satisfiable F ∧ Satisfiable F')

def claim_1 : Prop :=
  ∀ (α : Type) (F : Formula α) (C : Clause α) (x : Lit α),
    x ∈ C →
    (∀ D : Clause α, D ∈ F → LitInFormula F (negLit x) →
      Entails F (C ∪ (D \ {negLit x}))) →
    SatPreserving F (F ∪ {C})

end Audit.A2573s4
