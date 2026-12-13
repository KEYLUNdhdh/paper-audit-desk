import Mathlib

set_option autoImplicit false

namespace Audit.A2573s16

inductive Lit (V : Type) where
| pos : V -> Lit V
| neg : V -> Lit V

def compLit {V : Type} (l : Lit V) : Lit V :=
  match l with
  | Lit.pos v => Lit.neg v
  | Lit.neg v => Lit.pos v

def consistentAssign {V : Type} (tau : Lit V -> Option Bool) : Prop :=
  ∀ (v : V) (b : Bool), tau (Lit.pos v) = some b ↔ tau (Lit.neg v) = some (Bool.not b)

def satsClause {V : Type} (tau : Lit V -> Option Bool) (C : Set (Lit V)) : Prop :=
  ∃ l ∈ C, tau l = some true

def satsFormula {V : Type} (tau : Lit V -> Option Bool) (F : Finset (Set (Lit V))) : Prop :=
  ∀ C ∈ F, satsClause tau C

def logicallyImplies {V : Type} (F F' : Finset (Set (Lit V))) : Prop :=
  ∀ tau : Lit V -> Option Bool, consistentAssign tau -> satsFormula tau F -> satsFormula tau F'

def claim_1 : Prop :=
  ∀ (V : Type) (x : V) (n m : Nat) (a : Fin n -> Lit V) (b : Fin m -> Lit V)
    (F : Finset (Set (Lit V))),
    insert (Lit.pos x) (Set.range a) ∈ F ->
    insert (Lit.neg x) (Set.range b) ∈ F ->
    logicallyImplies F {Set.range a ∪ Set.range b}

end Audit.A2573s16
