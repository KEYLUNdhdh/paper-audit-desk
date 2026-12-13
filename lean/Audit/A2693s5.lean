import Mathlib

set_option autoImplicit false

namespace Audit.A2693s5

def diff2 (x y : Fin 5) : Prop :=
  (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
  (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) ∨
  (x = 4 ∧ y = 2) ∨ (x = 2 ∧ y = 4)

def GEdge (n : ℕ) (v w : List (Fin 5)) : Prop :=
  ∃ i : Fin n, diff2 (v.getD i 0) (w.getD i 0)

def GStarEdge (n : ℕ) (v w : List (Fin 5)) : Prop :=
  GEdge n v w ∧
    ∃ i j : Fin n, i ≠ j ∧ v.getD i 0 ≠ w.getD j 0

def IsGClique (n : ℕ) (s : Finset (List (Fin 5))) : Prop :=
  ∀ ⦃v w⦄, v ∈ s → w ∈ s → v ≠ w → GEdge n v w

def tableT : Finset (List (Fin 5)) :=
  [
    [0, 0, 0],
    [2, 0, 1],
    [1, 2, 0],
    [0, 1, 2],
    [2, 4, 3],
    [3, 2, 4],
    [4, 3, 2],
    [2, 2, 2]
  ].toFinset

def missing1 : List (Fin 5) := [2, 0, 1]
def missing2 : List (Fin 5) := [2, 4, 3]
def missing3 : List (Fin 5) := [3, 2, 4]
def missing4 : List (Fin 5) := [4, 3, 2]

def ListedMissing (x y : List (Fin 5)) : Prop :=
  (x = missing1 ∧ y = missing2) ∨
  (x = missing2 ∧ y = missing1) ∨
  (x = missing3 ∧ y = missing4) ∨
  (x = missing4 ∧ y = missing3)

def claim_1 : Prop :=
  tableT.card = 8 ∧
  IsGClique 3 tableT ∧
  (missing1 ∈ tableT ∧ missing2 ∈ tableT ∧
    missing3 ∈ tableT ∧ missing4 ∈ tableT) ∧
  (¬ GStarEdge 3 missing1 missing2 ∧
    ¬ GStarEdge 3 missing3 missing4) ∧
  ∀ ⦃x y⦄, x ∈ tableT → y ∈ tableT → x ≠ y →
    ¬ GStarEdge 3 x y → ListedMissing x y

end Audit.A2693s5
