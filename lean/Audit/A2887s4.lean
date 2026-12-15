import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2887s4

def absM (d : ℕ) (m : ℕ → ℕ → ℕ) : ℕ :=
  Finset.sum (Finset.range d) (fun i => Finset.sum (Finset.range d) (fun j => if i < j then m i j else 0))
def absDiff (d : ℕ) (l m : ℕ → ℕ → ℕ) : ℕ :=
  Finset.sum (Finset.range d) (fun i => Finset.sum (Finset.range d) (fun j => if i < j then Int.natAbs ((l i j : ℤ) - (m i j : ℤ)) else 0))
def rowSumDiff (d : ℕ) (m : ℕ → ℕ → ℕ) (i : ℕ) : ℤ :=
  (Finset.sum (Finset.range d) (fun j => if i < j then (m i j : ℤ) else 0)) - (Finset.sum (Finset.range d) (fun j => if j < i then (m j i : ℤ) else 0))
def claim_1 : Prop :=
  ∀ (d : ℕ) (lam : ℕ → ℕ) (m l : ℕ → ℕ → ℕ) (inn : (ℕ → ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℂ),
    (∀ i : ℕ, i < d → lam (i + 1) ≤ lam i) →
    absM d m = Finset.sum (Finset.range d) (fun i => Finset.sum (Finset.range d) (fun j => if i < j then m i j else 0)) →
    absDiff d l m = Finset.sum (Finset.range d) (fun i => Finset.sum (Finset.range d) (fun j => if i < j then Int.natAbs ((l i j : ℤ) - (m i j : ℤ)) else 0)) →
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ d ∧ rowSumDiff d m i ≠ rowSumDiff d l i) →
    inn m l = 0

end Audit.A2887s4
