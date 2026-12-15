import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s11

def desAux : Nat → List Nat → List Nat
| _, [] => []
| _, [_] => []
| s, x :: y :: xs => (s + x) :: desAux (s + x) (y :: xs)
def desList (α : List Nat) : List Nat := desAux 0 α
def leComp (γ α : List Nat) : Bool := (desList α).all (fun x => (desList γ).contains x)
def doffAux : Nat → List Nat → List Nat → Nat
| _, [], _ => 0
| w, a :: α, arm => w * (List.count 0 (List.take a arm)) + doffAux (w - 1) α (List.drop a arm)
def doffStat (α arm : List Nat) : Nat := doffAux (α.length - 1) α arm
def armDP (γ : List Nat) : List Nat := γ.flatMap List.range
def doffDP (α γ : List Nat) : Nat := doffStat α (armDP γ)
def allLists : Nat → Nat → Finset (List Nat)
| 0, _ => {[]}
| n + 1, b => {[]} ∪ (Finset.range (b + 1)).biUnion (fun x => (allLists n b).image (fun xs => x :: xs))
def compositionsOf (n : Nat) : Finset (List Nat) := (allLists n n).filter (fun β => β.sum = n ∧ ∀ x ∈ β, 0 < x)
def claim_1 : Prop :=
  ∀ (Bf Cf : List Nat → ℚ) (q : ℚ), q ≠ 0 → ∀ (n : Nat), 0 ≤ n → ∀ (α : List Nat), (∀ x ∈ α, 0 < x) → α.sum = n →
    Cf α = ∑ β ∈ (compositionsOf n).filter (fun β => leComp β α), (-q) ^ ((α.length : ℤ) - (β.length : ℤ)) * q ^ (-(doffDP (List.reverse α) (List.reverse β) : ℤ)) * Bf β

end Audit.A3257s11
