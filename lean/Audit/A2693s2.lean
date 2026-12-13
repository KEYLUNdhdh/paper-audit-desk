import Mathlib

set_option autoImplicit false

namespace Audit.A2693s2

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

def familiesOf (k : ℕ) (s0 s0prime s1 s2 s3 : Finset (List (Fin 4))) :
    Fin 5 → Finset (List (Fin 4)) :=
  fun x =>
    match x.val with
    | 0 => s0
    | 1 => s1
    | 2 => s2
    | 3 => s3
    | 4 => s0prime
    | _ => ∅

def IsSubstituted (k : ℕ)
    (s0 s0prime s1 s2 s3 : Finset (List (Fin 4)))
    (v : List (Fin 5)) : Prop :=
  ∃ m ∈ tableT, ∃ b : Fin 3 → List (Fin 4),
    (∀ i : Fin 3, b i ∈ familiesOf k s0 s0prime s1 s2 s3 (m.getD i 0)) ∧
    v = castBlock (b 0 ++ b 1 ++ b 2)

def claim_1 : Prop :=
  ∀ k : ℕ,
    ∀ s0 s0prime s1 s2 s3 : Finset (List (Fin 4)),
      s0.card = s0prime.card ∧ s1.card = s2.card →
      let a := s0.card
      let b := s1.card
      let c := s2.card
      let d := s3.card
      a + c = 2 ^ k → b + d = 2 ^ k →
      (∀ x ∈ s0, ∀ y ∈ s0, x ≠ y → GStarEdge k (castBlock x) (castBlock y)) ∧
      (∀ x ∈ s0prime, ∀ y ∈ s0prime, x ≠ y → GStarEdge k (castBlock x) (castBlock y)) ∧
      (∀ x ∈ s1, ∀ y ∈ s1, x ≠ y → GStarEdge k (castBlock x) (castBlock y)) ∧
      (∀ x ∈ s2, ∀ y ∈ s2, x ≠ y → GStarEdge k (castBlock x) (castBlock y)) ∧
      (∀ x ∈ s3, ∀ y ∈ s3, x ≠ y → GStarEdge k (castBlock x) (castBlock y)) ∧
      Disjoint s0 s0prime ∧ Disjoint s0 s1 ∧ Disjoint s0 s2 ∧
      Disjoint s0 s3 ∧ Disjoint s0prime s1 ∧ Disjoint s0prime s2 ∧
      Disjoint s0prime s3 ∧ Disjoint s1 s2 ∧ Disjoint s1 s3 ∧
      Disjoint s2 s3 ∧
      (∀ x ∈ s0, ∀ y ∈ s2, x ≠ y → GEdge k (castBlock x) (castBlock y)) ∧
      (∀ x ∈ s0prime, ∀ y ∈ s2, x ≠ y → GEdge k (castBlock x) (castBlock y)) ∧
      (∀ x ∈ s1, ∀ y ∈ s3, x ≠ y → GEdge k (castBlock x) (castBlock y)) →
      ∃ s : Finset (List (Fin 5)),
        (∀ v ∈ s, IsSubstituted k s0 s0prime s1 s2 s3 v) ∧
        IsClique (3 * k) s ∧
        s.card = a ^ 3 + 3 * a * b * c + 3 * a * c * d + c ^ 3 ∧
        a ^ 3 + 3 * a * b * c + 3 * a * c * d + c ^ 3 = 2 ^ (3 * k)

end Audit.A2693s2
