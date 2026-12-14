import Mathlib

set_option autoImplicit false

namespace Audit.A3262s10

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
def muPlusCut {V A : Type*} [DecidableEq A] [DecidableEq V] [Fintype A] (src tgt : A → V) (C : Finset A) (x : V) : Finset A := (C.filter (fun a => tgt a ≠ x)) ∪ (Finset.univ.filter (fun a => src a = x))
def muMinusCut {V A : Type*} [DecidableEq A] [DecidableEq V] [Fintype A] (src tgt : A → V) (C : Finset A) (x : V) : Finset A := (C.filter (fun a => src a ≠ x)) ∪ (Finset.univ.filter (fun a => tgt a = x))
def StrictSourceCut {V A : Type*} (src tgt : A → V) (C : Finset A) (x : V) : Prop := (∀ a : A, tgt a = x → a ∈ C) ∧ (∀ a : A, src a = x → a ∉ C)
def StrictSinkCut {V A : Type*} (src tgt : A → V) (C : Finset A) (x : V) : Prop := (∀ a : A, src a = x → a ∈ C) ∧ (∀ a : A, tgt a = x → a ∉ C)
def OneStepCut {V A : Type*} [DecidableEq A] [DecidableEq V] [Fintype A] (src tgt : A → V) (C D : Finset A) : Prop := (∃ x : V, StrictSourceCut src tgt C x ∧ D = muPlusCut src tgt C x) ∨ (∃ x : V, StrictSinkCut src tgt C x ∧ D = muMinusCut src tgt C x)
def IsSlice {V A : Type*} [DecidableEq A] (src tgt : A → V) (C : Finset A) (S : Set (V × Int)) : Prop := (∀ x : V, ∃! l : Int, (x, l) ∈ S) ∧ (∀ (a : A) (l : Int), (src a, l) ∈ S → (tgt a, l - delta C a) ∈ S ∨ ∃ l' : Int, (tgt a, l') ∈ S ∧ l - delta C a = l' - 1)
def tauInvImage {V : Type*} (S : Set (V × Int)) : Set (V × Int) := (fun v : V × Int => (v.1, v.2 - 1)) '' S
def StrictSourceSlice {V A : Type*} [DecidableEq A] (src tgt : A → V) (C : Finset A) (S : Set (V × Int)) (x : V × Int) : Prop := (∀ e : A × Int, (tgt e.1, e.2 - delta C e.1) = x → (src e.1, e.2) ∉ S) ∧ (∀ e : A × Int, (src e.1, e.2) = x → (tgt e.1, e.2 - delta C e.1) ∈ S)
def StrictSinkSlice {V A : Type*} [DecidableEq A] (src tgt : A → V) (C : Finset A) (S : Set (V × Int)) (x : V × Int) : Prop := (∀ e : A × Int, (src e.1, e.2) = x → (tgt e.1, e.2 - delta C e.1) ∉ S) ∧ (∀ e : A × Int, (tgt e.1, e.2 - delta C e.1) = x → (src e.1, e.2) ∈ S)
def muPlusSlice {V : Type*} (S : Set (V × Int)) (x : V × Int) : Set (V × Int) := (S \ {x}) ∪ {(x.1, x.2 - 1)}
def muMinusSlice {V : Type*} (S : Set (V × Int)) (x : V × Int) : Set (V × Int) := (S \ {x}) ∪ {(x.1, x.2 + 1)}
def OneStepSlice {V A : Type*} [DecidableEq A] (src tgt : A → V) (C : Finset A) (S T : Set (V × Int)) : Prop := (∃ x : V × Int, x ∈ S ∧ StrictSourceSlice src tgt C S x ∧ T = muPlusSlice S x) ∨ (∃ x : V × Int, x ∈ S ∧ StrictSinkSlice src tgt C S x ∧ T = muMinusSlice S x)
def claim_1 : Prop := ∀ {V A : Type*} [DecidableEq V] [DecidableEq A] [Fintype A] (src tgt : A → V) (C : Finset A), (∀ a : A, ∃ C' : Finset A, Compatible src tgt C C' ∧ a ∈ C') → (∀ a : A, ∃ (x : V) (L : List A), Chain src tgt x L x ∧ a ∈ L ∧ (L.map (fun b => if b ∈ C then 1 else 0)).sum ≤ 1) → ((∀ C₁ C₂ : Finset A, Compatible src tgt C C₁ → Compatible src tgt C C₂ → Relation.ReflTransGen (OneStepCut src tgt) C₁ C₂) ∧ (∀ S T : Set (V × Int), IsSlice src tgt C S → IsSlice src tgt C T → Relation.ReflTransGen (OneStepSlice src tgt C) S T))

end Audit.A3262s10
