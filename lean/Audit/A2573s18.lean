import Mathlib

set_option autoImplicit false

namespace Audit.A2573s18

inductive Lit (V : Type) where
| pos : V → Lit V
| neg : V → Lit V
deriving DecidableEq

def negLit {V : Type} : Lit V → Lit V
| .pos x => .neg x
| .neg x => .pos x

abbrev Clause (V : Type) := Finset (Lit V)
abbrev Formula (V : Type) := Finset (Clause V)

def IsAdmissibleAssign {V : Type} (a : Lit V → Option Bool) : Prop :=
  (∀ l : Lit V, a (negLit l) = (a l).map (fun b => !b)) ∧
  ∃ S : Finset (Lit V), ∀ l : Lit V, a l ≠ none → l ∈ S

def SatisfiesClause {V : Type} (a : Lit V → Option Bool) (C : Clause V) : Prop :=
  ∃ l ∈ C, a l = some true

def SatisfiesFormula {V : Type} (a : Lit V → Option Bool) (F : Formula V) : Prop :=
  ∀ C ∈ F, SatisfiesClause a C

def Satisfiable {V : Type} (F : Formula V) : Prop :=
  ∃ a : Lit V → Option Bool, IsAdmissibleAssign a ∧ SatisfiesFormula a F

def SatEquivalent {V : Type} (F G : Formula V) : Prop :=
  (Satisfiable F ∧ Satisfiable G) ∨ (¬ Satisfiable F ∧ ¬ Satisfiable G)

def UnitStepOnce {V : Type} [DecidableEq V] (F : Formula V) (l : Lit V) : Formula V :=
  (F.filter (fun C => l ∉ C)).image (fun C => C.erase (negLit l))

def IsUnitStep {V : Type} [DecidableEq V] (F G : Formula V) : Prop :=
  ∃ l : Lit V, ({l} : Clause V) ∈ F ∧ G = UnitStepOnce F l

def UpReachable {V : Type} [DecidableEq V] (F G : Formula V) : Prop :=
  Relation.ReflTransGen (IsUnitStep (V := V)) F G

def IsFixpoint {V : Type} (F : Formula V) : Prop :=
  ∀ l : Lit V, ({l} : Clause V) ∉ F

def IsUnitPropagationResult {V : Type} [DecidableEq V] (F G : Formula V) : Prop :=
  UpReachable F G ∧ IsFixpoint G

def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Formula V),
    ∃ G : Formula V, IsUnitPropagationResult F G ∧ SatEquivalent F G

end Audit.A2573s18
