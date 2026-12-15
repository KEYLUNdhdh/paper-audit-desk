import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s30

def claim_1 : Prop := ∀ (p q : ℕ) (b : ℤ) (D : Finset ℤ),
  Nat.Prime p → p < q → D.Nonempty →
  (∀ (k : ℕ) (b' : ℤ), k = 0 → (1 : ℕ) = (Nat.choose (D.card) 0) → True) ∧
  (∀ (k : ℕ) (b' : ℤ), k = 0 → (D.sum (fun x => if b' = 0 then (1 : ℤ) else (0 : ℤ))) = if b' = 0 then (1 : ℤ) else (0 : ℤ)) ∧
  (∀ (k : ℕ) (b' : ℤ), k = 0 → (if b' = 0 then (1 : ℤ) else (0 : ℤ)) = if b' = 0 then (1 : ℤ) else (0 : ℤ))

end Audit.A3348s30
