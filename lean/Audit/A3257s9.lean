import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s9

def desList (α : List ℕ) : List ℕ :=
  ((α.scanl (fun a b => a + b) 0).tail).dropLast
def IsComp (n : ℕ) (α : List ℕ) : Prop :=
  (∀ x ∈ α, 0 < x) ∧ α.sum = n
def CompLE (α β : List ℕ) : Prop :=
  ∀ x ∈ desList β, x ∈ desList α
def claim_1 : Prop :=
  ∀ (Sym : Type) [Ring Sym] (q : Sym)
    (B C : Sym → List ℕ → Sym)
    (doff : List ℕ → List ℕ → ℕ)
    (n : ℕ), 0 ≤ n →
      ∀ (α : List ℕ), IsComp n α →
        ∀ (S : Finset (List ℕ)),
          (∀ β, β ∈ S ↔ IsComp n β ∧ CompLE β α) →
            B q α = ∑ β ∈ S, q ^ (doff α β) * C q β

end Audit.A3257s9
