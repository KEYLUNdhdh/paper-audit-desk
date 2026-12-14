import Mathlib

set_option autoImplicit false

namespace Audit.A3262s2

open Classical
inductive Chain {V A : Type*} (src tgt : A → V) : V → List A → V → Prop where
| nil {x : V} : Chain src tgt x [] x
| cons {x y z : V} {a : A} {l : List A} (hs : src a = x) (ht : tgt a = y) (h : Chain src tgt y l z) : Chain src tgt x (a :: l) z
def srcD {V A : Type*} (src tgt : A → V) : A ⊕ A → V := fun s => match s with | Sum.inl a => src a | Sum.inr a => tgt a
def tgtD {V A : Type*} (src tgt : A → V) : A ⊕ A → V := fun s => match s with | Sum.inl a => tgt a | Sum.inr a => src a
def gradeStep {A : Type*} [DecidableEq A] (C : Finset A) : A ⊕ A → Int := fun s => match s with | Sum.inl a => if a ∈ C then 1 else 0 | Sum.inr a => if a ∈ C then -1 else 0
def gradeWalk {A : Type*} [DecidableEq A] (C : Finset A) (L : List (A ⊕ A)) : Int := (L.map (gradeStep C)).sum
def delta {A : Type*} [DecidableEq A] (C : Finset A) (a : A) : Int := if a ∈ C then 1 else 0
def srcCD {V A : Type*} [DecidableEq A] (src tgt : A → V) (C : Finset A) : (A ⊕ A) × Int → V × Int := fun e => match e.1 with | Sum.inl a => (src a, e.2) | Sum.inr a => (tgt a, e.2)
def tgtCD {V A : Type*} [DecidableEq A] (src tgt : A → V) (C : Finset A) : (A ⊕ A) × Int → V × Int := fun e => match e.1 with | Sum.inl a => (tgt a, e.2 - delta C a) | Sum.inr a => (src a, e.2 + delta C a)
def claim_1 : Prop := ∀ {V A : Type*} [DecidableEq A] (src tgt : A → V) (C : Finset A) (x₀ y₀ : V) (L : List (A ⊕ A)), Chain (srcD src tgt) (tgtD src tgt) x₀ L y₀ → ∀ xt : V × Int, xt.1 = x₀ → (∃! w : {L' : List ((A ⊕ A) × Int) // ∃ y : V × Int, Chain (srcCD src tgt C) (tgtCD src tgt C) xt L' y}, (∃ y : V × Int, Chain (srcCD src tgt C) (tgtCD src tgt C) xt w.1 y ∧ w.1.map Prod.fst = L ∧ (x₀ = y₀ → y = (xt.1, xt.2 - gradeWalk C L))))

end Audit.A3262s2
