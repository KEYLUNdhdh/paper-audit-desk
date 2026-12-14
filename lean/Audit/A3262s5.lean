import Mathlib

set_option autoImplicit false

namespace Audit.A3262s5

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
def claim_1 : Prop := ∀ {V A : Type*} [DecidableEq V] [DecidableEq A] [Fintype A] (src tgt : A → V) (C : Finset A) (x : V), (StrictSourceCut src tgt C x → Compatible src tgt C (muPlusCut src tgt C x) ∧ StrictSinkCut src tgt (muPlusCut src tgt C x) x ∧ muMinusCut src tgt (muPlusCut src tgt C x) x = C) ∧ (StrictSinkCut src tgt C x → Compatible src tgt C (muMinusCut src tgt C x) ∧ StrictSourceCut src tgt (muMinusCut src tgt C x) x ∧ muPlusCut src tgt (muMinusCut src tgt C x) x = C)

end Audit.A3262s5
