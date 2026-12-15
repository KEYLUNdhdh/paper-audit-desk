import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s6

def Mcount (α : Type) [Field α] [Fintype α] [DecidableEq α] (D : Finset α) (k : ℕ) (b : α) : ℕ :=
  Finset.card (Finset.univ.filter (fun x : Fin k → α => Function.Injective x ∧ (∀ i, x i ∈ D) ∧ Finset.sum Finset.univ x = b))
def dval (α : Type) [Field α] [Fintype α] [DecidableEq α] (k : ℕ) : ℤ :=
  (Mcount α (Finset.univ \ {0}) k 1 : ℤ) - (Mcount α (Finset.univ \ {0}) k 0 : ℤ)
def claim_1 : Prop :=
  ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (p q n k : ℕ),
    p.Prime → CharP α p → Fintype.card α = q → n = q - 1 → 0 < n →
    1 ≤ k → k ≤ n → 0 < k →
    (q : ℤ) * (Mcount α (Finset.univ \ {0}) k 0 : ℤ) =
      ((q - 1).descFactorial k : ℤ) - ((q : ℤ) - 1) * dval α k

end Audit.A3348s6
