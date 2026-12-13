import Mathlib

set_option autoImplicit false

namespace Audit.A2693s7

def diff2 (x y : Fin 5) : Prop :=
  (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
  (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) ∨
  (x = 4 ∧ y = 2) ∨ (x = 2 ∧ y = 4)

def GEdge (n : ℕ) (v w : List (Fin 5)) : Prop :=
  ∃ i : Fin n, diff2 (v.getD i 0) (w.getD i 0)

def GStarEdge (n : ℕ) (v w : List (Fin 5)) : Prop :=
  GEdge n v w ∧
    ∃ i j : Fin n, i ≠ j ∧ v.getD i 0 ≠ w.getD j 0

def IsClique (n : ℕ) (s : Finset (List (Fin 5))) : Prop :=
  ∀ ⦃v w⦄, v ∈ s → w ∈ s → v ≠ w → GStarEdge n v w

def castBlock (v : List (Fin 4)) : List (Fin 5) :=
  v.map fun x => x.castLE (by omega)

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

def s0 : Finset (List (Fin 4)) :=
  [
    [0,0,0], [0,0,1,2], [0,2,1,3], [0,2,3,0], [0,3,3,2],
    [1,0,2,0], [2,1,0,0], [2,1,1,2], [2,2,2,0], [2,3,0,1],
    [2,3,2,2], [3,1,3,2]
  ].toFinset

def s0prime : Finset (List (Fin 4)) :=
  [
    [0,3,0,3], [1,0,1,1], [1,1,1,3], [1,1,3,0], [1,3,2,3],
    [1,3,3,1], [2,2,1,1], [3,0,0,1], [3,0,2,2], [3,1,0,3],
    [3,2,2,3], [3,2,3,1]
  ].toFinset

def s2 : Finset (List (Fin 4)) :=
  [
    [0,2,1,1], [1,1,3,2], [2,3,0,3], [3,0,2,0]
  ].toFinset

def s1 : Finset (List (Fin 4)) :=
  [
    [1,0,0,0], [1,0,1,2], [1,2,1,3], [1,2,3,0], [1,3,3,2],
    [2,0,2,0], [3,1,0,0], [3,1,1,2], [3,2,2,0], [3,3,0,1],
    [3,3,2,2], [0,1,3,2]
  ].toFinset

def s3 : Finset (List (Fin 4)) :=
  [
    [1,2,1,1], [2,1,3,2], [3,3,0,3], [0,0,2,0]
  ].toFinset

def familiesOf (s0 s0prime s1 s2 s3 : Finset (List (Fin 4))) :
    Fin 5 → Finset (List (Fin 4)) :=
  fun x =>
    match x.val with
    | 0 => s0
    | 1 => s1
    | 2 => s2
    | 3 => s3
    | 4 => s0prime
    | _ => ∅

def IsSubstituted (v : List (Fin 5)) : Prop :=
  ∃ m ∈ tableT, ∃ b : Fin 3 → List (Fin 4),
    (∀ i : Fin 3, b i ∈ familiesOf s0 s0prime s1 s2 s3 (m.getD i 0)) ∧
    v = castBlock (b 0 ++ b 1 ++ b 2)

def claim_1 : Prop :=
  s0.card = 12 ∧ s0prime.card = 12 ∧ s1.card = 12 ∧
  s2.card = 4 ∧ s3.card = 4 ∧
  s0.card + s2.card = 2 ^ 4 ∧
  s1.card + s3.card = 2 ^ 4 ∧
  ∃ s : Finset (List (Fin 5)),
    (∀ v ∈ s, IsSubstituted v) ∧
    IsClique 12 s ∧
    s.card = 12 ^ 3 + 3 * 12 * 12 * 4 + 3 * 12 * 4 * 4 + 4 ^ 3 ∧
    12 ^ 3 + 3 * 12 * 12 * 4 + 3 * 12 * 4 * 4 + 4 ^ 3 = 2 ^ 12

end Audit.A2693s7
