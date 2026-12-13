import Mathlib

set_option autoImplicit false

namespace Audit.A3038s2

def XbarTy {d : Nat} (Xfam : Fin d → Type) (S : Finset (Fin d)) : Type :=
  ∀ i, if i ∈ S then Xfam i × Xfam i else Xfam i

def projPair {d : Nat} (Xfam : Fin d → Type) (S : Finset (Fin d))
    (x : XbarTy Xfam S) (i : Fin d) : Xfam i × Xfam i :=
  if h : i ∈ S then Eq.mp (dif_pos h) (x i)
  else (Eq.mp (dif_neg h) (x i), Eq.mp (dif_neg h) (x i))

def projBase {d : Nat} (Xfam : Fin d → Type) (S : Finset (Fin d))
    (x : XbarTy Xfam S) (i : Fin d) : Xfam i :=
  if h : i ∈ S then (Eq.mp (dif_pos h) (x i)).1
  else Eq.mp (dif_neg h) (x i)

def HatPred {d : Nat} (Xfam : Fin d → Type) {S T : Finset (Fin d)}
    (x : XbarTy Xfam S) (y : XbarTy Xfam T) : Prop :=
  ∀ i, (i ∈ S \ T →
      projBase Xfam T y i = (projPair Xfam S x i).1 ∨
      projBase Xfam T y i = (projPair Xfam S x i).2) ∧
    (i ∉ S \ T → projPair Xfam T y i = projPair Xfam S x i)

def maxGroupCard {d : Nat} (A : Finset (Fin d) → Type)
    [∀ S, Fintype (A S)] : Nat :=
  Finset.sup Finset.univ.powerset (fun S => Fintype.card (A S))

def IsAdditiveRestrictive {d : Nat} (Xfam : Fin d → Type)
    (A : Finset (Fin d) → Type) [∀ S, AddCommGroup (A S)]
    (Y Yc : ∀ S, Set (XbarTy Xfam S))
    (F : ∀ S, {x : XbarTy Xfam S // x ∈ Y S} → A S) : Prop :=
  (∀ S x, x ∈ Yc S → x ∈ Y S) ∧
  (∀ S (x : {x : XbarTy Xfam S // x ∈ Y S}), F S x = 0 ↔ x.1 ∈ Yc S) ∧
  ((Finset.univ : Finset (Fin d)) ≠ ∅ → True) ∧
  (∀ S, S.Nonempty → ∀ x : XbarTy Xfam S,
    x ∈ Y S ↔ ∀ T : Finset (Fin d), T ⊂ S → ∀ y : XbarTy Xfam T,
      HatPred Xfam x y → y ∈ Yc T) ∧
  (∀ (S : Finset (Fin d)) (s : Fin d), s ∈ S →
    ∀ (x1 x2 x3 : {x : XbarTy Xfam S // x ∈ Y S})
      (p1 p2 p3 : Xfam s),
      projPair Xfam S x1.1 s = (p1, p2) →
      projPair Xfam S x2.1 s = (p2, p3) →
      projPair Xfam S x3.1 s = (p1, p3) →
      (∀ i, i ≠ s → projPair Xfam S x1.1 i = projPair Xfam S x2.1 i) →
      (∀ i, i ≠ s → projPair Xfam S x1.1 i = projPair Xfam S x3.1 i) →
      F S x1 + F S x2 = F S x3)

def claim_1 : Prop :=
  ∀ {d : Nat} (Xfam : Fin d → Type) [∀ i, Fintype (Xfam i)]
    (A : Finset (Fin d) → Type) [∀ S, AddCommGroup (A S)] [∀ S, Fintype (A S)]
    (Y Yc : ∀ S, Set (XbarTy Xfam S))
    (F : ∀ S, {x : XbarTy Xfam S // x ∈ Y S} → A S),
    IsAdditiveRestrictive Xfam A Y Yc F →
    ∀ S : Finset (Fin d),
      ((Nat.card {x : XbarTy Xfam (∅ : Finset (Fin d)) // x ∈ Yc ∅} : Real) /
        (Nat.card (XbarTy Xfam (∅ : Finset (Fin d))) : Real)) ^ (2 ^ S.card) *
        ((maxGroupCard A : Real) ^ (3 ^ S.card))⁻¹ ≤
      (Nat.card {x : XbarTy Xfam S // x ∈ Yc S} : Real) /
        (Nat.card (XbarTy Xfam S) : Real)

end Audit.A3038s2
