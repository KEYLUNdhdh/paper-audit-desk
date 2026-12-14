import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s4

def IsPref {α : Type} (a b : List α) : Prop := ∃ t : List α, a ++ t = b
def IsProperPref {α : Type} (a b : List α) : Prop :=
  IsPref a b ∧ a.length < b.length
def IsSuff {α : Type} (a b : List α) : Prop := ∃ t : List α, t ++ a = b
def IsProperSuff {α : Type} (a b : List α) : Prop :=
  IsSuff a b ∧ a.length < b.length
def IsInfixOf {α : Type} (d whole : List α) : Prop :=
  ∃ a b : List α, a ++ d ++ b = whole
def Sset {α : Type} (D : Set (List α)) (w : Nat) : Set (List α) :=
  {s | ∃ d : List α, d ∈ D ∧ IsSuff s d ∧ w < s.length}
def Prec {α : Type} [LinearOrder α] (a b : List α) : Prop :=
  List.Lex (· < ·) a b
def claim_1 : Prop :=
  ∀ (α : Type) [LinearOrder α] (Sigma : Set α) (w : Nat) (E : Set (List α))
    (sharp dollar : α) (T : List α) (D : Set (List α))
    (f : List α → List α) (x x' : List α),
    1 ≤ w →
    (∀ e : List α, e ∈ E → e.length = w ∧ ∀ c : α, c ∈ e → c ∈ Sigma) →
    (∀ c : α, c ∈ Sigma → sharp < c ∧ dollar < c) →
    sharp ∉ Sigma → dollar ∉ Sigma →
    (∀ c : α, c ∈ T → c ∈ Sigma) →
    (∀ d : List α, d ∈ D ↔
      IsInfixOf d (sharp :: (T ++ List.replicate w dollar)) ∧
      (∃! p : List α, IsProperPref p d ∧
        p ∈ E ∪ {[sharp], List.replicate w dollar}) ∧
      (∃! q : List α, IsProperSuff q d ∧
        q ∈ E ∪ {[sharp], List.replicate w dollar}) ∧
      (∀ z : List α, IsInfixOf z d →
        z ∈ E ∪ {[sharp], List.replicate w dollar} →
        IsProperPref z d ∨ IsProperSuff z d)) →
    (∀ y : List α, IsSuff y (sharp :: (T ++ List.replicate w dollar)) →
      w < y.length → IsPref (f y) y ∧ f y ∈ Sset D w ∧
      ∀ s : List α, s ∈ Sset D w → IsPref s y → s = f y) →
    IsSuff x (sharp :: (T ++ List.replicate w dollar)) →
    IsSuff x' (sharp :: (T ++ List.replicate w dollar)) →
    w < x.length → w < x'.length →
    Prec (f x) (f x') → Prec x x'

end Audit.A3499s4
