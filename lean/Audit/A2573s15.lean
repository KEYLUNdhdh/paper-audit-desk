import Mathlib

set_option autoImplicit false

namespace Audit.A2573s15

inductive Lit (V : Type) where
| pos (v : V) : Lit V
| neg (v : V) : Lit V
deriving DecidableEq

def compl {V : Type} : Lit V → Lit V
| Lit.pos v => Lit.neg v
| Lit.neg v => Lit.pos v

abbrev Clause (V : Type) := Finset (Lit V)

abbrev Formula (V : Type) := Finset (Clause V)

def Consist {V : Type} (s : Finset (Lit V)) (a : Lit V → Bool) : Prop :=
∀ l, l ∈ s → compl l ∈ s ∧ a (compl l) = Bool.not (a l)

def SatClause {V : Type} (s : Finset (Lit V)) (a : Lit V → Bool) (C : Clause V) : Prop :=
∃ l, l ∈ C ∧ l ∈ s ∧ a l = true

def SatFormula {V : Type} (s : Finset (Lit V)) (a : Lit V → Bool) (F : Formula V) : Prop :=
∀ C, C ∈ F → SatClause s a C

def SatisfiableF {V : Type} (F : Formula V) : Prop :=
∃ s a, Consist s a ∧ SatFormula s a F

def LogImplies {V : Type} (F F' : Formula V) : Prop :=
∀ s a, Consist s a → SatFormula s a F → SatFormula s a F'

def SatPres {V : Type} (F F' : Formula V) : Prop :=
¬ SatisfiableF F ∨ (SatisfiableF F ∧ SatisfiableF F')

def UnsatPres {V : Type} (F F' : Formula V) : Prop :=
SatisfiableF F ∨ (¬ SatisfiableF F ∧ ¬ SatisfiableF F')

def SatEquiv {V : Type} (F F' : Formula V) : Prop :=
(SatisfiableF F ∧ SatisfiableF F') ∨ (¬ SatisfiableF F ∧ ¬ SatisfiableF F')

def claim_1 : Prop :=
∀ (V : Type) [DecidableEq V] (F F' : Formula V) (C : Clause V),
  ((∅ : Clause V) ∈ F → ¬ SatisfiableF F) ∧
  (LogImplies F F' ↔ ∀ s a, Consist s a → SatFormula s a F → SatFormula s a F') ∧
  (SatPres F F' ↔ (¬ SatisfiableF F ∨ (SatisfiableF F ∧ SatisfiableF F'))) ∧
  (UnsatPres F F' ↔ (SatisfiableF F ∨ (¬ SatisfiableF F ∧ ¬ SatisfiableF F'))) ∧
  (SatEquiv F F' ↔ ((SatisfiableF F ∧ SatisfiableF F') ∨ (¬ SatisfiableF F ∧ ¬ SatisfiableF F'))) ∧
  (SatEquiv F F' ↔ (SatPres F F' ∧ UnsatPres F F')) ∧
  (LogImplies F F' → SatPres F F') ∧
  (SatPres F F' ↔ UnsatPres F' F) ∧
  UnsatPres F (insert C F) ∧
  SatPres F (F.erase C)

end Audit.A2573s15
