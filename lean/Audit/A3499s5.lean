import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s5

def Prec {α : Type} [LinearOrder α] (a b : List α) : Prop :=
  List.Lex (· < ·) a b
def ElemLarge {α : Type} (T : List α) (w : Nat) (sharp dollar : α) (i : Nat) :
    List α :=
  if i = T.length then sharp :: (T ++ List.replicate w dollar)
  else T.drop i ++ List.replicate w dollar
def ElemSmall {α : Type} (T : List α) (dollar : α) (i : Nat) : List α :=
  if i = T.length then [dollar] else (T ++ [dollar]).drop i
def claim_1 : Prop :=
  ∀ (α : Type) [LinearOrder α] (Sigma : Set α) (w : Nat)
    (sharp dollar : α) (T : List α) (n i j : Nat),
    1 ≤ w →
    (∀ c : α, c ∈ Sigma → sharp < c ∧ dollar < c) →
    sharp ∉ Sigma → dollar ∉ Sigma →
    (∀ c : α, c ∈ T → c ∈ Sigma) →
    n = T.length → i ≤ n → j ≤ n →
    (Prec (ElemLarge T w sharp dollar i) (ElemLarge T w sharp dollar j) ↔
    Prec (ElemSmall T dollar i) (ElemSmall T dollar j))

end Audit.A3499s5
