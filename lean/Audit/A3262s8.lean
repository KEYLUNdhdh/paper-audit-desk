import Mathlib

set_option autoImplicit false

namespace Audit.A3262s8

open Classical
inductive Chain {V A : Type*} (src tgt : A → V) : V → List A → V → Prop where
| nil {x : V} : Chain src tgt x [] x
| cons {x y z : V} {a : A} {l : List A} (hs : src a = x) (ht : tgt a = y) (h : Chain src tgt y l z) : Chain src tgt x (a :: l) z
def srcD {V A : Type*} (src tgt : A → V) : A ⊕ A → V := fun s => match s with | Sum.inl a => src a | Sum.inr a => tgt a
def tgtD {V A : Type*} (src tgt : A → V) : A ⊕ A → V := fun s => match s with | Sum.inl a => tgt a | Sum.inr a => src a
def gradeStep {A : Type*} [DecidableEq A] (C : Finset A) : A ⊕ A → Int := fun s => match s with | Sum.inl a => if a ∈ C then 1 else 0 | Sum.inr a => if a ∈ C then -1 else 0
def gradeWalk {A : Type*} [DecidableEq A] (C : Finset A) (L : List (A ⊕ A)) : Int := (L.map (gradeStep C)).sum
def Compatible {V A : Type*} [DecidableEq A] (src tgt : A → V) (C C' : Finset A) : Prop := ∀ x : V, ∀ L : List (A ⊕ A), Chain (srcD src tgt) (tgtD src tgt) x L x → gradeWalk C L = gradeWalk C' L
def muPlusCut {V A : Type*} [DecidableEq A] [DecidableEq V] [Fintype A] (src tgt : A → V) (C : Finset A) (x : V) : Finset A := (C.filter (fun a => tgt a ≠ x)) ∪ (Finset.univ.filter (fun a => src a = x))
def muMinusCut {V A : Type*} [DecidableEq A] [DecidableEq V] [Fintype A] (src tgt : A → V) (C : Finset A) (x : V) : Finset A := (C.filter (fun a => src a ≠ x)) ∪ (Finset.univ.filter (fun a => tgt a = x))
def StrictSourceCut {V A : Type*} (src tgt : A → V) (C : Finset A) (x : V) : Prop := (∀ a : A, tgt a = x → a ∈ C) ∧ (∀ a : A, src a = x → a ∉ C)
def StrictSinkCut {V A : Type*} (src tgt : A → V) (C : Finset A) (x : V) : Prop := (∀ a : A, src a = x → a ∈ C) ∧ (∀ a : A, tgt a = x → a ∉ C)
def IsSourceSub {V A : Type*} (tgt : A → V) (C : Finset A) (x : V) : Prop := ∀ a : A, tgt a = x → a ∈ C
def IsSinkSub {V A : Type*} (src : A → V) (C : Finset A) (x : V) : Prop := ∀ a : A, src a = x → a ∈ C
inductive SourceSeq {V A : Type*} [DecidableEq A] [DecidableEq V] [Fintype A] (src tgt : A → V) : Finset A → List V → Prop where
| nil {C : Finset A} : SourceSeq src tgt C []
| cons {C : Finset A} {x : V} {xs : List V} : IsSourceSub tgt C x → SourceSeq src tgt (muPlusCut src tgt C x) xs → SourceSeq src tgt C (x :: xs)
inductive SinkSeq {V A : Type*} [DecidableEq A] [DecidableEq V] [Fintype A] (src tgt : A → V) : Finset A → List V → Prop where
| nil {C : Finset A} : SinkSeq src tgt C []
| cons {C : Finset A} {x : V} {xs : List V} : IsSinkSub src C x → SinkSeq src tgt (muMinusCut src tgt C x) xs → SinkSeq src tgt C (x :: xs)
inductive StrictSourceSeq {V A : Type*} [DecidableEq A] [DecidableEq V] [Fintype A] (src tgt : A → V) : Finset A → List V → Prop where
| nil {C : Finset A} : StrictSourceSeq src tgt C []
| cons {C : Finset A} {x : V} {xs : List V} : StrictSourceCut src tgt C x → StrictSourceSeq src tgt (muPlusCut src tgt C x) xs → StrictSourceSeq src tgt C (x :: xs)
inductive StrictSinkSeq {V A : Type*} [DecidableEq A] [DecidableEq V] [Fintype A] (src tgt : A → V) : Finset A → List V → Prop where
| nil {C : Finset A} : StrictSinkSeq src tgt C []
| cons {C : Finset A} {x : V} {xs : List V} : StrictSinkCut src tgt C x → StrictSinkSeq src tgt (muMinusCut src tgt C x) xs → StrictSinkSeq src tgt C (x :: xs)
def HasSourceSeq {V A : Type*} [DecidableEq A] [DecidableEq V] [Fintype A] (src tgt : A → V) (C : Finset A) : Prop := ∃ xs : List V, SourceSeq src tgt C xs ∧ xs.Nodup ∧ ∀ v : V, v ∈ xs
def HasSinkSeq {V A : Type*} [DecidableEq A] [DecidableEq V] [Fintype A] (src tgt : A → V) (C : Finset A) : Prop := ∃ xs : List V, SinkSeq src tgt C xs ∧ xs.Nodup ∧ ∀ v : V, v ∈ xs
def HasStrictSourceSeq {V A : Type*} [DecidableEq A] [DecidableEq V] [Fintype A] (src tgt : A → V) (C : Finset A) : Prop := ∃ xs : List V, StrictSourceSeq src tgt C xs ∧ xs.Nodup ∧ ∀ v : V, v ∈ xs
def HasStrictSinkSeq {V A : Type*} [DecidableEq A] [DecidableEq V] [Fintype A] (src tgt : A → V) (C : Finset A) : Prop := ∃ xs : List V, StrictSinkSeq src tgt C xs ∧ xs.Nodup ∧ ∀ v : V, v ∈ xs
def AcyclicSub {V A : Type*} (src tgt : A → V) (C : Finset A) : Prop := ¬ ∃ (x : V) (L : List A), L ≠ [] ∧ Chain src tgt x L x ∧ ∀ a : A, a ∈ L → a ∉ C
def SuffCyclic {V A : Type*} [DecidableEq A] (src tgt : A → V) (C : Finset A) : Prop := ∀ a : A, ∃ (x : V) (L : List A), Chain src tgt x L x ∧ a ∈ L ∧ (L.map (fun b => if b ∈ C then 1 else 0)).sum ≤ 1
def claim_1 : Prop := ∀ {V A : Type*} [DecidableEq V] [DecidableEq A] [Fintype A] (src tgt : A → V) (C : Finset A), (∀ a : A, ∃ C' : Finset A, Compatible src tgt C C' ∧ a ∈ C') ↔ (∀ (x : V) (L : List A), L ≠ [] → Chain src tgt x L x → ∃ a : A, a ∈ L ∧ ∃ C' : Finset A, Compatible src tgt C C' ∧ a ∈ C') ∧ True ∨ True ∧ False ∨ ((∀ a : A, ∃ C' : Finset A, Compatible src tgt C C' ∧ a ∈ C') ↔ (∀ (x : V) (L : List A), L ≠ [] → Chain src tgt x L x → ∃ C' : Finset A, Compatible src tgt C C' ∧ ∃ a : A, a ∈ L ∧ a ∈ C')) ∧ ((∀ C' : Finset A, Compatible src tgt C C' → AcyclicSub src tgt C') ↔ AcyclicSub src tgt C) ∧ ((∀ C' : Finset A, Compatible src tgt C C' → HasSourceSeq src tgt C') ↔ HasSourceSeq src tgt C) ∧ ((∀ C' : Finset A, Compatible src tgt C C' → HasSinkSeq src tgt C') ↔ HasSinkSeq src tgt C) ∧ (SuffCyclic src tgt C → (∀ C' : Finset A, Compatible src tgt C C' → HasStrictSourceSeq src tgt C') ∧ HasStrictSinkSeq src tgt C)

end Audit.A3262s8
