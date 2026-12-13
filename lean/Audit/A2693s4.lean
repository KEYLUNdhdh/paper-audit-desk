import Mathlib

set_option autoImplicit false

namespace Audit.A2693s4

def diff2 (x y : Fin 5) : Prop :=
  (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
  (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) ∨
  (x = 4 ∧ y = 2) ∨ (x = 2 ∧ y = 4)

def GEdge (n : ℕ) (v w : List (Fin 5)) : Prop :=
  ∃ i : Fin n, diff2 (v.getD i 0) (w.getD i 0)

def GStarEdge (n : ℕ) (v w : List (Fin 5)) : Prop :=
  GEdge n v w ∧
    ∃ i j : Fin n, i ≠ j ∧ v.getD i 0 ≠ w.getD j 0

def castBlock (v : List (Fin 4)) : List (Fin 5) :=
  v.map fun x => x.castLE (by omega)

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

def s1prime : Finset (List (Fin 4)) :=
  [
    [1,3,0,3], [2,0,1,1], [2,1,1,3], [2,1,3,0], [2,3,2,3],
    [2,3,3,1], [3,2,1,1], [0,0,0,1], [0,0,2,2], [0,1,0,3],
    [0,2,2,3], [0,2,3,1]
  ].toFinset

def s3 : Finset (List (Fin 4)) :=
  [
    [1,2,1,1], [2,1,3,2], [3,3,0,3], [0,0,2,0]
  ].toFinset

def InternalStarClique (x : Finset (List (Fin 4))) : Prop :=
  ∀ ⦃u v⦄, u ∈ x → v ∈ x → u ≠ v →
    GStarEdge 4 (castBlock u) (castBlock v)

def InternalClique (x : Finset (List (Fin 4))) : Prop :=
  ∀ ⦃u v⦄, u ∈ x → v ∈ x → u ≠ v →
    GEdge 4 (castBlock u) (castBlock v)

def claim_1 : Prop :=
  InternalStarClique s0 ∧
  InternalStarClique s0prime ∧
  InternalStarClique s1 ∧
  InternalStarClique s2 ∧
  InternalStarClique s3 ∧
  Disjoint s0 s0prime ∧ Disjoint s0 s1 ∧ Disjoint s0 s2 ∧
  Disjoint s0 s3 ∧ Disjoint s0prime s1 ∧ Disjoint s0prime s2 ∧
  Disjoint s0prime s3 ∧ Disjoint s1 s2 ∧ Disjoint s1 s3 ∧
  Disjoint s2 s3 ∧
  InternalClique (s0 ∪ s2) ∧
  InternalClique (s0prime ∪ s2) ∧
  InternalClique (s1 ∪ s3) ∧
  s0.card = 12 ∧ s0prime.card = 12 ∧ s1.card = 12 ∧
  s2.card = 4 ∧ s3.card = 4 ∧
  s1prime.card = 12

end Audit.A2693s4
