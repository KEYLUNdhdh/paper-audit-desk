import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s7

open scoped Classical
structure MyQ where
  V : Type
  E : V → V → Type
def Arr (Q : MyQ) := Σ x, Σ y, Q.E x y
def sArr {Q : MyQ} (a : Arr Q) : Q.V := a.1
def eArr {Q : MyQ} (a : Arr Q) : Q.V := a.2.1
def ZE (Q : MyQ) (C : Set (Arr Q)) : Q.V × ℤ → Q.V × ℤ → Type :=
  fun u v => {a : Q.E u.1 v.1 // ((⟨u.1, v.1, a⟩ : Arr Q) ∈ C ∧ v.2 = u.2 - 1) ∨ ((⟨u.1, v.1, a⟩ : Arr Q) ∉ C ∧ v.2 = u.2)}
def IsSlice {Q : MyQ} (C : Set (Arr Q)) (S : Set (Q.V × ℤ)) : Prop :=
  (∀ x : Q.V, ∃! l : ℤ, (x, l) ∈ S) ∧
  ∀ {u v : Q.V × ℤ} (a : ZE Q C u v), u ∈ S → v ∈ S ∨ (v.1, v.2 + 1) ∈ S
def CS {Q : MyQ} (C : Set (Arr Q)) (S : Set (Q.V × ℤ)) : Set (Arr Q) :=
  {a | ∀ {u v : Q.V × ℤ} (b : ZE Q C u v), u ∈ S → v ∈ S → (⟨u.1, v.1, b.1⟩ : Arr Q) ≠ a}
def StrictSourceSlice {Q : MyQ} (C : Set (Arr Q)) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) : Prop :=
  x ∈ S ∧ (∀ {u : Q.V × ℤ} (a : ZE Q C u x), u ∉ S) ∧ (∀ {v : Q.V × ℤ} (a : ZE Q C x v), v ∈ S)
def StrictSinkSlice {Q : MyQ} (C : Set (Arr Q)) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) : Prop :=
  x ∈ S ∧ (∀ {v : Q.V × ℤ} (a : ZE Q C x v), v ∉ S) ∧ (∀ {u : Q.V × ℤ} (a : ZE Q C u x), u ∈ S)
def StrictSource {Q : MyQ} (C : Set (Arr Q)) (x : Q.V) : Prop :=
  (∀ a : Arr Q, eArr a = x → a ∈ C) ∧ (∀ a : Arr Q, sArr a = x → a ∉ C)
def StrictSink {Q : MyQ} (C : Set (Arr Q)) (x : Q.V) : Prop :=
  (∀ a : Arr Q, sArr a = x → a ∈ C) ∧ (∀ a : Arr Q, eArr a = x → a ∉ C)
def muPlusSliceSet {Q : MyQ} (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) : Set (Q.V × ℤ) :=
  {v | (v ∈ S ∧ v ≠ x) ∨ v = (x.1, x.2 - 1)}
def muMinusSliceSet {Q : MyQ} (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) : Set (Q.V × ℤ) :=
  {v | (v ∈ S ∧ v ≠ x) ∨ v = (x.1, x.2 + 1)}
def muPlus {Q : MyQ} (C : Set (Arr Q)) (x : Q.V) : Set (Arr Q) :=
  {a | (a ∈ C ∧ eArr a ≠ x) ∨ sArr a = x}
def muMinus {Q : MyQ} (C : Set (Arr Q)) (x : Q.V) : Set (Arr Q) :=
  {a | (a ∈ C ∧ sArr a ≠ x) ∨ eArr a = x}
def claim_1 : Prop :=
  ∀ (Q : MyQ) (C : Set (Arr Q)) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ),
    IsSlice C S → x ∈ S →
    ((StrictSourceSlice C S x ↔ StrictSource (CS C S) x.1) ∧
     (StrictSourceSlice C S x → muPlus (CS C S) x.1 = CS C (muPlusSliceSet S x))) ∧
    ((StrictSinkSlice C S x ↔ StrictSink (CS C S) x.1) ∧
     (StrictSinkSlice C S x → muMinus (CS C S) x.1 = CS C (muMinusSliceSet S x)))

end Audit.A3262s7
