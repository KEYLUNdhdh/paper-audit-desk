import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s8

universe u v

structure QuiverData where
  V : Type u
  A : Type v
  s : A → V
  e : A → V

inductive WalkStep (Q : QuiverData.{u, v}) where
  | fwd (a : Q.A) : WalkStep Q
  | bwd (a : Q.A) : WalkStep Q

def stepSrc (Q : QuiverData.{u, v}) : WalkStep Q → Q.V
  | WalkStep.fwd a => Q.s a
  | WalkStep.bwd a => Q.e a

def stepTgt (Q : QuiverData.{u, v}) : WalkStep Q → Q.V
  | WalkStep.fwd a => Q.e a
  | WalkStep.bwd a => Q.s a

structure Walk (Q : QuiverData.{u, v}) where
  steps : List (WalkStep Q)
  consistent : ∀ i, (h : i + 1 < steps.length) →
    stepTgt Q (steps.get ⟨i, Nat.lt_of_succ_lt h⟩) =
    stepSrc Q (steps.get ⟨i + 1, h⟩)

def Walk.isCyclic (Q : QuiverData.{u, v}) (w : Walk Q) : Prop :=
  match w.steps with
  | [] => True
  | hd :: _ =>
    match w.steps.reverse with
    | [] => True
    | last :: _ => stepSrc Q hd = stepTgt Q last

structure Path (Q : QuiverData.{u, v}) where
  arrows : List Q.A
  consistent : ∀ i, (h : i + 1 < arrows.length) →
    Q.e (arrows.get ⟨i, Nat.lt_of_succ_lt h⟩) =
    Q.s (arrows.get ⟨i + 1, h⟩)

def Path.isCycle (Q : QuiverData.{u, v}) (p : Path Q) : Prop :=
  p.arrows ≠ [] ∧
  match p.arrows, p.arrows.reverse with
  | hd :: _, last :: _ => Q.e last = Q.s hd
  | _, _ => False

noncomputable def stepGrading (Q : QuiverData.{u, v}) (C : Set Q.A) : WalkStep Q → ℤ
  | WalkStep.fwd a => Set.indicator C (fun _ => (1 : ℤ)) a
  | WalkStep.bwd a => - Set.indicator C (fun _ => (1 : ℤ)) a

noncomputable def walkGrading (Q : QuiverData.{u, v}) (C : Set Q.A) (w : Walk Q) : ℤ :=
  (w.steps.map (stepGrading Q C)).sum

def Compatible (Q : QuiverData.{u, v}) (C C' : Set Q.A) : Prop :=
  ∀ w : Walk Q, w.isCyclic Q → walkGrading Q C w = walkGrading Q C' w

def HasEnoughCompatibles (Q : QuiverData.{u, v}) (C : Set Q.A) : Prop :=
  ∀ a : Q.A, ∃ C', Compatible Q C C' ∧ a ∈ C'

noncomputable def Path.grading (Q : QuiverData.{u, v}) (C : Set Q.A) (p : Path Q) : ℤ :=
  (p.arrows.map (fun a => Set.indicator C (fun _ => (1 : ℤ)) a)).sum

def IsSufficientlyCyclic (Q : QuiverData.{u, v}) (C : Set Q.A) : Prop :=
  ∀ a : Q.A, ∃ p : Path Q, p.isCycle Q ∧ a ∈ p.arrows ∧ p.grading Q C ≤ 1

def IsAcyclicQuiver (Q : QuiverData.{u, v}) (C : Set Q.A) : Prop :=
  ∀ p : Path Q, p.isCycle Q → ∃ a ∈ p.arrows, a ∈ C

def IsStrictSource (Q : QuiverData.{u, v}) (C : Set Q.A) (x : Q.V) : Prop :=
  (∀ a : Q.A, Q.e a = x → a ∈ C) ∧
  (∀ a : Q.A, Q.s a = x → a ∉ C)

def IsStrictSink (Q : QuiverData.{u, v}) (C : Set Q.A) (x : Q.V) : Prop :=
  (∀ a : Q.A, Q.s a = x → a ∈ C) ∧
  (∀ a : Q.A, Q.e a = x → a ∉ C)

def IsSourceInQC (Q : QuiverData.{u, v}) (C : Set Q.A) (x : Q.V) : Prop :=
  ∀ a : Q.A, a ∉ C → Q.e a ≠ x

def IsSinkInQC (Q : QuiverData.{u, v}) (C : Set Q.A) (x : Q.V) : Prop :=
  ∀ a : Q.A, a ∉ C → Q.s a ≠ x

def cutMutationPlus (Q : QuiverData.{u, v}) (C : Set Q.A) (x : Q.V) : Set Q.A :=
  (C \ {a | Q.e a = x}) ∪ {a | Q.s a = x}

def cutMutationMinus (Q : QuiverData.{u, v}) (C : Set Q.A) (x : Q.V) : Set Q.A :=
  (C \ {a | Q.s a = x}) ∪ {a | Q.e a = x}

def iterateCutMutationPlus (Q : QuiverData.{u, v}) (C : Set Q.A) : List Q.V → Set Q.A
  | [] => C
  | x :: xs => cutMutationPlus Q (iterateCutMutationPlus Q C xs) x

def iterateCutMutationMinus (Q : QuiverData.{u, v}) (C : Set Q.A) : List Q.V → Set Q.A
  | [] => C
  | x :: xs => cutMutationMinus Q (iterateCutMutationMinus Q C xs) x

def IsCSourceSequence (Q : QuiverData.{u, v}) [Fintype Q.V] (C : Set Q.A) (xs : List Q.V) : Prop :=
  xs.Nodup ∧ xs.length = Fintype.card Q.V ∧
  ∀ (i : ℕ) (h : i < xs.length),
    let Ci := iterateCutMutationPlus Q C (xs.take i).reverse
    IsSourceInQC Q Ci (xs.get ⟨i, h⟩)

def IsStrictCSourceSequence (Q : QuiverData.{u, v}) [Fintype Q.V] (C : Set Q.A) (xs : List Q.V) : Prop :=
  xs.Nodup ∧ xs.length = Fintype.card Q.V ∧
  ∀ (i : ℕ) (h : i < xs.length),
    let Ci := iterateCutMutationPlus Q C (xs.take i).reverse
    IsStrictSource Q Ci (xs.get ⟨i, h⟩)

def IsCSinkSequence (Q : QuiverData.{u, v}) [Fintype Q.V] (C : Set Q.A) (xs : List Q.V) : Prop :=
  xs.Nodup ∧ xs.length = Fintype.card Q.V ∧
  ∀ (i : ℕ) (h : i < xs.length),
    let Ci := iterateCutMutationMinus Q C (xs.take i).reverse
    IsSinkInQC Q Ci (xs.get ⟨i, h⟩)

def IsStrictCSinkSequence (Q : QuiverData.{u, v}) [Fintype Q.V] (C : Set Q.A) (xs : List Q.V) : Prop :=
  xs.Nodup ∧ xs.length = Fintype.card Q.V ∧
  ∀ (i : ℕ) (h : i < xs.length),
    let Ci := iterateCutMutationMinus Q C (xs.take i).reverse
    IsStrictSink Q Ci (xs.get ⟨i, h⟩)

def claim_1 : Prop :=
  ∀ (Q : QuiverData.{u, v}) [Fintype Q.V] (C : Set Q.A),
    let cond_a := HasEnoughCompatibles Q C
    let cond_a' := ∀ p : Path Q, p.isCycle Q → ∃ a ∈ p.arrows, ∃ C', Compatible Q C C' ∧ a ∈ C'
    let cond_b := ∀ C', Compatible Q C C' → IsAcyclicQuiver Q C'
    let cond_b' := IsAcyclicQuiver Q C
    let cond_c := ∀ C', Compatible Q C C' → ∃ xs, IsCSourceSequence Q C' xs
    let cond_c' := ∃ xs, IsCSourceSequence Q C xs
    let cond_d := ∀ C', Compatible Q C C' → ∃ xs, IsCSinkSequence Q C' xs
    let cond_d' := ∃ xs, IsCSinkSequence Q C xs
    let cond_strict_c := ∀ C', Compatible Q C C' → ∃ xs, IsStrictCSourceSequence Q C' xs
    let cond_strict_c' := ∃ xs, IsStrictCSourceSequence Q C xs
    let cond_strict_d := ∀ C', Compatible Q C C' → ∃ xs, IsStrictCSinkSequence Q C' xs
    let cond_strict_d' := ∃ xs, IsStrictCSinkSequence Q C xs
    (cond_a ↔ cond_a') ∧
    (cond_a ↔ cond_b) ∧
    (cond_a ↔ cond_b') ∧
    (cond_a ↔ cond_c) ∧
    (cond_a ↔ cond_c') ∧
    (cond_a ↔ cond_d) ∧
    (cond_a ↔ cond_d') ∧
    (IsSufficientlyCyclic Q C →
      ((cond_c ↔ cond_strict_c) ∧
       (cond_c' ↔ cond_strict_c') ∧
       (cond_d ↔ cond_strict_d) ∧
       (cond_d' ↔ cond_strict_d')))

end Audit.A3262s8
