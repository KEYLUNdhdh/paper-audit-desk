import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s6

open scoped Classical
structure MyQ where
  V : Type
  E : V → V → Type
def Arr (Q : MyQ) := Σ x, Σ y, Q.E x y
def ZE (Q : MyQ) (C : Set (Arr Q)) : Q.V × ℤ → Q.V × ℤ → Type :=
  fun u v => {a : Q.E u.1 v.1 // ((⟨u.1, v.1, a⟩ : Arr Q) ∈ C ∧ v.2 = u.2 - 1) ∨ ((⟨u.1, v.1, a⟩ : Arr Q) ∉ C ∧ v.2 = u.2)}
def IsSlice {Q : MyQ} (C : Set (Arr Q)) (S : Set (Q.V × ℤ)) : Prop :=
  (∀ x : Q.V, ∃! l : ℤ, (x, l) ∈ S) ∧
  ∀ {u v : Q.V × ℤ} (a : ZE Q C u v), u ∈ S → v ∈ S ∨ (v.1, v.2 + 1) ∈ S
def StrictSourceSlice {Q : MyQ} (C : Set (Arr Q)) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) : Prop :=
  x ∈ S ∧ (∀ {u : Q.V × ℤ} (a : ZE Q C u x), u ∉ S) ∧ (∀ {v : Q.V × ℤ} (a : ZE Q C x v), v ∈ S)
def StrictSinkSlice {Q : MyQ} (C : Set (Arr Q)) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) : Prop :=
  x ∈ S ∧ (∀ {v : Q.V × ℤ} (a : ZE Q C x v), v ∉ S) ∧ (∀ {u : Q.V × ℤ} (a : ZE Q C u x), u ∈ S)
def muPlusSlice (S : Set (α := Nat)) : True := trivial
def muPlusSliceSet {Q : MyQ} (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) : Set (Q.V × ℤ) :=
  {v | (v ∈ S ∧ v ≠ x) ∨ v = (x.1, x.2 - 1)}
def muMinusSliceSet {Q : MyQ} (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) : Set (Q.V × ℤ) :=
  {v | (v ∈ S ∧ v ≠ x) ∨ v = (x.1, x.2 + 1)}
def claim_1 : Prop :=
  ∀ (Q : MyQ) (C : Set (Arr Q)) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ),
    (IsSlice C S → StrictSourceSlice C S x →
      IsSlice C (muPlusSliceSet S x) ∧ StrictSinkSlice C (muPlusSliceSet S x) (x.1, x.2 - 1) ∧ muMinusSliceSet (muPlusSliceSet S x) (x.1, x.2 - 1) = S) ∧
    (IsSlice C S → StrictSinkSlice C S x →
      IsSlice C (muMinusSliceSet S x) ∧ StrictSourceSlice C (muMinusSliceSet S x) (x.1, x.2 + 1) ∧ muPlusSliceSet (muMinusSliceSet S x) (x.1, x.2 + 1) = S)

end Audit.A3262s6
