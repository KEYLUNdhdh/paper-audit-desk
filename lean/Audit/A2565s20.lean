import Mathlib

set_option autoImplicit false

namespace Audit.A2565s20

inductive Lit where
  | pos : ℕ → Lit
  | neg : ℕ → Lit
deriving DecidableEq

abbrev Clause := Finset Lit
abbrev Formula := Finset Clause

def negLit : Lit → Lit
  | .pos n => .neg n
  | .neg n => .pos n

def SatisfiesClause (S : Finset Lit) (C : Clause) : Prop :=
  ∃ l ∈ C, l ∈ S

def SatisfiesFormula (S : Finset Lit) (F : Formula) : Prop :=
  (∀ l ∈ S, negLit l ∉ S) ∧ ∀ C ∈ F, SatisfiesClause S C

def Satisfiable (F : Formula) : Prop :=
  ∃ S, SatisfiesFormula S F

def LogicallyImplies (F : Formula) (C : Clause) : Prop :=
  ∀ S, SatisfiesFormula S F → SatisfiesClause S C

inductive Forced (F : Formula) : Lit → Prop where
  | step {D : Clause} {l : Lit} :
      D ∈ F → l ∈ D → (∀ m ∈ D, m ≠ l → Forced F (negLit m)) → Forced F l

def UPConflict (F : Formula) : Prop :=
  (∅ : Clause) ∈ F ∨ ∃ l, Forced F l ∧ Forced F (negLit l)

def negUnits (C : Clause) : Formula :=
  C.image fun l => {negLit l}

def AsymTaut (F : Formula) (C : Clause) : Prop :=
  UPConflict (F ∪ negUnits C)

def HasRAT (F : Formula) (C : Clause) (x : Lit) : Prop :=
  x ∈ C ∧ ∀ D ∈ F, negLit x ∈ D → AsymTaut F (C ∪ D.erase (negLit x))

def SatPreserving (F G : Formula) : Prop :=
  ¬Satisfiable F ∨ (Satisfiable F ∧ Satisfiable G)

def LitInFormula (F : Formula) (l : Lit) : Prop :=
  ∃ C ∈ F, l ∈ C

def GenRATCondition (F : Formula) (C : Clause) (x : Lit) : Prop :=
  ∀ D ∈ F, LitInFormula F (negLit x) →
    LogicallyImplies F (C ∪ D.erase (negLit x))

inductive Step where
  | add : Clause → Step
  | del : Clause → Step
deriving DecidableEq

inductive DRATSteps : Formula → List Step → Formula → Prop where
  | nil {F : Formula} : DRATSteps F [] F
  | add {F : Formula} {C : Clause} {seq : List Step} {G : Formula} :
      ((∃ x, x ∈ C ∧ HasRAT F C x) ∨ (C = ∅ ∧ UPConflict F)) →
      DRATSteps (insert C F) seq G →
      DRATSteps F (Step.add C :: seq) G
  | del {F : Formula} {C : Clause} {seq : List Step} {G : Formula} :
      DRATSteps (F.erase C) seq G →
      DRATSteps F (Step.del C :: seq) G

def DRATRefutation (F : Formula) (seq : List Step) : Prop :=
  ∃ G, DRATSteps F seq G ∧ (∅ : Clause) ∈ G

inductive SatPresReach : Formula → Formula → Prop where
  | refl {F : Formula} : SatPresReach F F
  | step {F G H : Formula} :
      SatPreserving F G → SatPresReach G H → SatPresReach F H

def ProofOfUnsatisfiability (F : Formula) : Prop :=
  ∃ G, (∅ : Clause) ∈ G ∧ SatPresReach F G

def claim_1 : Prop :=
  (∀ (F : Formula) (C : Clause) (x : Lit), x ∈ C → GenRATCondition F C x →
    SatPreserving F (insert C F)) ∧
  (∀ (F : Formula) (C : Clause), SatPreserving F (F.erase C)) ∧
  (∀ (F : Formula) (seq : List Step), DRATRefutation F seq →
    ProofOfUnsatisfiability F)

end Audit.A2565s20
