import Mathlib

set_option autoImplicit false

namespace Audit.A3262s4

structure MyQuiver where
  V : Type
  A : Type
  src : A → V
  tgt : A → V

inductive Walk (Q : MyQuiver) : Q.V → Q.V → Type
  | nil (x : Q.V) : Walk Q x x
  | cons {x y z : Q.V} (a : Q.A) (d : Bool)
      (h : (d = true ∧ x = Q.src a ∧ y = Q.tgt a) ∨ (d = false ∧ x = Q.tgt a ∧ y = Q.src a))
      (p : Walk Q y z) : Walk Q x z

noncomputable def indZ {Q : MyQuiver} (C : Set Q.A) (a : Q.A) : ℤ :=
  Set.indicator C (fun _ => (1 : ℤ)) a

noncomputable def grade {Q : MyQuiver} (C : Set Q.A) {x y : Q.V} : Walk Q x y → ℤ
  | Walk.nil _ => 0
  | Walk.cons a d _ p =>
      (if d = true then indZ C a else -indZ C a) + grade C p

def Compatible {Q : MyQuiver} (C C' : Set Q.A) : Prop :=
  ∀ (x : Q.V) (p : Walk Q x x), grade C p = grade C' p

def ConnectedQ (Q : MyQuiver) : Prop :=
  Nonempty Q.V ∧ ∀ x y : Q.V, Nonempty (Walk Q x y)

noncomputable def zTgt {Q : MyQuiver} (C : Set Q.A) (a : Q.A) (l : ℤ) : Q.V × ℤ :=
  (Q.tgt a, l - indZ C a)

def isSlice {Q : MyQuiver} (C : Set Q.A) (S : Set (Q.V × ℤ)) : Prop :=
  (∀ x : Q.V, ∃! l : ℤ, (x, l) ∈ S) ∧
    (∀ (a : Q.A) (l : ℤ), (Q.src a, l) ∈ S →
      zTgt C a l ∈ S ∨ ((zTgt C a l).1, (zTgt C a l).2 + 1) ∈ S)

def SliceQ {Q : MyQuiver} (C : Set Q.A) :=
  {S : Set (Q.V × ℤ) // isSlice C S}

def sliceRel {Q : MyQuiver} {C : Set Q.A} (S T : SliceQ C) : Prop :=
  ∃ n : ℤ, T.1 = (fun p : Q.V × ℤ => (p.1, p.2 + n)) '' S.1

def csOf {Q : MyQuiver} {C : Set Q.A} (S : SliceQ C) : Set Q.A :=
  {a | ¬ ∃ l : ℤ, (Q.src a, l) ∈ S.1 ∧ zTgt C a l ∈ S.1}

def piIso {Q : MyQuiver} {C : Set Q.A} (S : SliceQ C) : Prop :=
  Function.Bijective (fun v : {p : Q.V × ℤ // p ∈ S.1} => v.1.1) ∧
    Function.Bijective
      (fun arr : {al : Q.A × ℤ // (Q.src al.1, al.2) ∈ S.1 ∧ zTgt C al.1 al.2 ∈ S.1} =>
        (⟨arr.1.1, fun h => h ⟨arr.1.2, arr.2.1, arr.2.2⟩⟩ : {a : Q.A // a ∉ csOf S}))

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (Q : MyQuiver) (C : Set Q.A),
    ConnectedQ Q →
    ∃ F : Quot (@sliceRel Q C) → {C' : Set Q.A // Compatible C C'},
      Function.Bijective F ∧
        (∀ S : SliceQ C, (F (Quot.mk _ S)).1 = csOf S) ∧
        (∀ S : SliceQ C, piIso S)

end Audit.A3262s4
