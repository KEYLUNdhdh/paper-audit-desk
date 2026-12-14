import Mathlib

set_option autoImplicit false

namespace Audit.A3262s6

open Classical
def delta {A : Type*} [DecidableEq A] (C : Finset A) (a : A) : Int := if a ∈ C then 1 else 0
def IsSlice {V A : Type*} [DecidableEq A] (src tgt : A → V) (C : Finset A) (S : Set (V × Int)) : Prop := (∀ x : V, ∃! l : Int, (x, l) ∈ S) ∧ (∀ (a : A) (l : Int), (src a, l) ∈ S → (tgt a, l - delta C a) ∈ S ∨ ∃ l' : Int, (tgt a, l') ∈ S ∧ l - delta C a = l' - 1)
def StrictSourceSlice {V A : Type*} [DecidableEq A] (src tgt : A → V) (C : Finset A) (S : Set (V × Int)) (x : V × Int) : Prop := (∀ e : A × Int, (tgt e.1, e.2 - delta C e.1) = x → (src e.1, e.2) ∉ S) ∧ (∀ e : A × Int, (src e.1, e.2) = x → (tgt e.1, e.2 - delta C e.1) ∈ S)
def StrictSinkSlice {V A : Type*} [DecidableEq A] (src tgt : A → V) (C : Finset A) (S : Set (V × Int)) (x : V × Int) : Prop := (∀ e : A × Int, (src e.1, e.2) = x → (tgt e.1, e.2 - delta C e.1) ∉ S) ∧ (∀ e : A × Int, (tgt e.1, e.2 - delta C e.1) = x → (src e.1, e.2) ∈ S)
def muPlusSlice {V : Type*} (S : Set (V × Int)) (x : V × Int) : Set (V × Int) := (S \ {x}) ∪ {(x.1, x.2 - 1)}
def muMinusSlice {V : Type*} (S : Set (V × Int)) (x : V × Int) : Set (V × Int) := (S \ {x}) ∪ {(x.1, x.2 + 1)}
def claim_1 : Prop := ∀ {V A : Type*} [DecidableEq A] (src tgt : A → V) (C : Finset A) (S : Set (V × Int)), IsSlice src tgt C S → ∀ x : V × Int, x ∈ S → (StrictSourceSlice src tgt C S x → IsSlice src tgt C (muPlusSlice S x) ∧ StrictSinkSlice src tgt C (muPlusSlice S x) (x.1, x.2 - 1) ∧ muMinusSlice (muPlusSlice S x) (x.1, x.2 - 1) = S) ∧ (StrictSinkSlice src tgt C S x → IsSlice src tgt C (muMinusSlice S x) ∧ StrictSourceSlice src tgt C (muMinusSlice S x) (x.1, x.2 + 1) ∧ muPlusSlice (muMinusSlice S x) (x.1, x.2 + 1) = S)

end Audit.A3262s6
