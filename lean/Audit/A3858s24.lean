import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3858s24

def SuppMatching {F : Type} [Field F] {k h : Nat}
    (Adj : Fin k → Fin h → Prop) (c : Fin h → Fin k → F) : Prop :=
  ∀ (j : Fin h) (i : Fin k), Adj i j ↔ c j i ≠ 0

def GenPos {F : Type} [Field F] {k h : Nat}
    (Adj : Fin k → Fin h → Prop) (c : Fin h → Fin k → F) : Prop :=
  ∀ (I : Finset (Fin h)) (J : Finset (Fin k)) (e : ↥I ≃ ↥J),
    (∀ (i : ↥I), Adj ((e i : ↥J) : Fin k) (i : Fin h)) →
    Matrix.det (Matrix.of fun (p : ↥I) (q : ↥I) => c (p : Fin h) ((e q : ↥J) : Fin k)) ≠ 0

def HallCond {k h : Nat} (Adj : Fin k → Fin h → Prop)
    (S : Finset (Fin k)) (T : Finset (Fin h)) : Prop :=
  ∀ S' : Finset (Fin k), S' ⊆ S →
    S'.card ≤ ({j : Fin h | j ∉ T ∧ ∃ i ∈ S', Adj i j} : Set (Fin h)).ncard

def Correctable {F : Type} [Field F] {k h : Nat}
    (c : Fin h → Fin k → F) (S : Finset (Fin k)) (T : Finset (Fin h)) : Prop :=
  ∀ x y : Fin k → F,
    (∀ i, i ∉ S → x i = y i) →
    (∀ j, j ∉ T → ∑ i, c j i * x i = ∑ i, c j i * y i) →
    ∀ i, i ∈ S → x i = y i

def GenPyramid {F : Type} [Field F] {k h : Nat}
    (Adj : Fin k → Fin h → Prop) (c : Fin h → Fin k → F) : Prop :=
  ∀ S : Finset (Fin k), ∀ T : Finset (Fin h),
    HallCond Adj S T → Correctable c S T

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (k h : Nat)
    (c : Fin h → Fin k → F) (Adj : Fin k → Fin h → Prop),
    (∀ (i : Fin k) (j : Fin h), Adj i j ↔ c j i ≠ 0) →
    (GenPyramid Adj c ↔ (SuppMatching Adj c ∧ GenPos Adj c))

end Audit.A3858s24
