import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s10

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
  ∀ (q : ℚ), q ≠ 0 → ∀ (γ α : List Nat), (∀ x ∈ γ, 0 < x) → (∀ x ∈ α, 0 < x) → γ.sum = α.sum → leComp γ α = true →
    (∑ β ∈ (compositionsOf α.sum).filter (fun β => leComp γ β ∧ leComp β α), (-1 : ℚ) ^ ((α.length : ℤ) - (β.length : ℤ)) * q ^ (((α.length : ℤ) - (β.length : ℤ)) + (doffDP β γ : ℤ) - (doffDP (List.reverse α) (List.reverse β) : ℤ))) = if (leComp γ α ∧ γ ≠ α) then 0 else 1

end Audit.A3257s10
