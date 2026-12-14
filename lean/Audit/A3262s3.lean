import Mathlib

set_option autoImplicit false

namespace Audit.A3262s3

open Classical
inductive Chain {V A : Type*} (src tgt : A → V) : V → List A → V → Prop where
| nil {x : V} : Chain src tgt x [] x
| cons {x y z : V} {a : A} {l : List A} (hs : src a = x) (ht : tgt a = y) (h : Chain src tgt y l z) : Chain src tgt x (a :: l) z
def srcD {V A : Type*} (src tgt : A → V) : A ⊕ A → V := fun s => match s with | Sum.inl a => src a | Sum.inr a => tgt a
def tgtD {V A : Type*} (src tgt : A → V) : A ⊕ A → V := fun s => match s with | Sum.inl a => tgt a | Sum.inr a => src a
def gradeStep {A : Type*} [DecidableEq A] (C : Finset A) : A ⊕ A → Int := fun s => match s with | Sum.inl a => if a ∈ C then 1 else 0 | Sum.inr a => if a ∈ C then -1 else 0
def gradeWalk {A : Type*} [DecidableEq A] (C : Finset A) (L : List (A ⊕ A)) : Int := (L.map (gradeStep C)).sum
def Compatible {V A : Type*} [DecidableEq A] (src tgt : A → V) (C C' : Finset A) : Prop := ∀ x : V, ∀ L : List (A ⊕ A), Chain (srcD src tgt) (tgtD src tgt) x L x → gradeWalk C L = gradeWalk C' L
def delta {A : Type*} [DecidableEq A] (C : Finset A) (a : A) : Int := if a ∈ C then 1 else 0
def claim_1 : Prop := ∀ {V A : Type*} [DecidableEq A] (src tgt : A → V) (C C' : Finset A), Compatible src tgt C C' ↔ ∃ (fV : (V × Int) ≃ (V × Int)) (fA : (A × Int) ≃ (A × Int)), (∀ v : V × Int, (fV v).1 = v.1) ∧ (∀ e : A × Int, (fA e).1 = e.1) ∧ (∀ v : V × Int, fV (v.1, v.2 + 1) = ((fV v).1, (fV v).2 + 1)) ∧ (∀ e : A × Int, fA (e.1, e.2 + 1) = ((fA e).1, (fA e).2 + 1)) ∧ (∀ e : A × Int, fV (src e.1, e.2) = (src (fA e).1, (fA e).2)) ∧ (∀ e : A × Int, fV (tgt e.1, e.2 - delta C e.1) = (tgt (fA e).1, (fA e).2 - delta C' (fA e).1))

end Audit.A3262s3
