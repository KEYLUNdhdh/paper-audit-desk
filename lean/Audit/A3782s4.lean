import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3782s4

def TwistedEval {F : Type} [Field F] (k t h : Nat) (eta : F) (a : Nat -> F) (x : F) : F :=
  (∑ i ∈ Finset.range k, a i * x ^ i) + eta * a h * x ^ (k - 1 + t)
def IsCodeword {F : Type} [Field F] (n k t h : Nat) (alpha v : Nat -> F) (eta : F) (c : Fin n -> F) : Prop :=
  ∃ a : Nat -> F, ∀ j : Fin n, c j = v (j.val + 1) * TwistedEval k t h eta a (alpha (j.val + 1))
def UVal {F : Type} [Field F] (n : Nat) (alpha : Nat -> F) (i : Nat) : F :=
  ∏ j ∈ (Finset.Icc 1 n).erase i, (alpha i - alpha j)⁻¹
def LVal {F : Type} [Field F] (n : Nat) (alpha : Nat -> F) (m : Int) : F :=
  ∑ l ∈ Finset.Icc 1 n, UVal n alpha l * (alpha l) ^ (((n : Int) - 1) + m)
def LTilde {F : Type} [Field F] (n k t h : Nat) (alpha : Nat -> F) (eta : F) : F :=
  (∑ m ∈ Finset.Icc 1 (k - h - 1), LVal n alpha (m : Int) * LVal n alpha (((k : Int) + (t : Int) - (h : Int) - 1) - (m : Int))) - eta⁻¹ * (1 + eta * LVal n alpha ((k : Int) + (t : Int) - (h : Int) - 1))
def BetaEntry {F : Type} [Field F] (n k t h : Nat) (alpha v : Nat -> F) (eta : F) (j r : Nat) : F :=
  if r ≤ n - (k + t + 1) then
    (UVal n alpha j / v j) * (alpha j) ^ r
  else if r = n - (k + t + 1) + 1 then
    (UVal n alpha j / v j) * ((alpha j) ^ (n - (h + 1)) - (∑ m ∈ Finset.Icc 1 (k - h - 1), LVal n alpha (m : Int) * (alpha j) ^ (n - (h + 1) - m)) + LTilde n k t h alpha eta * (alpha j) ^ (n - (k + t)))
  else
    (UVal n alpha j / v j) * ((alpha j) ^ (n - (k + t - (r - (n - (k + t + 1) + 1)))) - LVal n alpha ((r - (n - (k + t + 1) + 1) : Nat) : Int) * (alpha j) ^ (n - (k + t)))
def claim_1 : Prop :=
  ∀ (q n k t h : Nat) (F : Type) [Field F] [Finite F],
    Nat.card F = q -> IsPrimePow q ->
    0 < n -> 0 < k -> 0 < t -> h < k -> k ≤ q ->
    ∀ (eta : F) (alpha v : Nat -> F),
      eta ≠ 0 ->
      (∀ i j : Nat, 1 ≤ i -> i ≤ n -> 1 ≤ j -> j ≤ n -> i ≠ j -> alpha i ≠ alpha j) ->
      (∀ i : Nat, 1 ≤ i -> i ≤ n -> v i ≠ 0) ->
      ∀ (m : Int) (c : Fin n -> F),
        IsCodeword n k t h alpha v eta c ↔ ∀ r : Fin (n - k), ∑ j : Fin n, BetaEntry n k t h alpha v eta (j.val + 1) r.val * c j = 0

end Audit.A3782s4
