import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s13

def desList (α : List ℕ) : List ℕ :=
  ((α.scanl (fun a b => a + b) 0).tail).dropLast
def IsComp (n : ℕ) (α : List ℕ) : Prop :=
  (∀ x ∈ α, 0 < x) ∧ α.sum = n
def CompLE (α β : List ℕ) : Prop :=
  ∀ x ∈ desList β, x ∈ desList α
def claim_1 : Prop :=
  ∀ (SR : Type) [Ring SR] (q : SR)
    (doff : List ℕ → List ℕ → ℕ)
    (invCoeff : List ℕ → List ℕ → SR)
    (nablaB nablaC sumBelow sumTouch : List ℕ → SR),
    (∀ (α : List ℕ) (S : Finset (List ℕ)),
      (∀ β, β ∈ S ↔ IsComp α.sum β ∧ CompLE β α) →
        nablaB α = ∑ β ∈ S, q ^ (doff α β) * nablaC β) →
    (∀ (α : List ℕ) (S : Finset (List ℕ)),
      (∀ β, β ∈ S ↔ IsComp α.sum β ∧ CompLE β α) →
        sumBelow α = ∑ β ∈ S, q ^ (doff α β) * sumTouch β) →
    (∀ (α : List ℕ) (S : Finset (List ℕ)),
      (∀ β, β ∈ S ↔ IsComp α.sum β ∧ CompLE β α) →
        nablaC α = ∑ β ∈ S, invCoeff α β * nablaB β) →
    (∀ (α : List ℕ) (S : Finset (List ℕ)),
      (∀ β, β ∈ S ↔ IsComp α.sum β ∧ CompLE β α) →
        sumTouch α = ∑ β ∈ S, invCoeff α β * sumBelow β) →
    ((∀ (n : ℕ) (α : List ℕ), IsComp n α → nablaB α = sumBelow α) ↔
      (∀ (n : ℕ) (α : List ℕ), IsComp n α → nablaC α = sumTouch α))

end Audit.A3257s13
