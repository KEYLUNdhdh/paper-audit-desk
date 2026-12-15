import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s13

def CompOf (a : List ℕ) (n : ℕ) : Prop := (∀ x ∈ a, 0 < x) ∧ a.sum = n
def ConjBelow : Prop := ∀ (n : ℕ) (a : List ℕ) (q t : ℚ) (nabB : List ℕ → ℚ) (e : ℕ → ℚ) (inner : ℚ → ℚ → ℚ) (area dinv : List ℕ → ℤ) (doff : List ℕ → List ℕ → ℤ) (paths : List ℕ → Finset (List ℕ)), CompOf a n → inner (nabB a) (e n) = ∑ D ∈ paths a, t ^ (area D) * q ^ (dinv D + doff a D)
def ConjTouch : Prop := ∀ (n : ℕ) (a : List ℕ) (q t : ℚ) (nabC : List ℕ → ℚ) (e : ℕ → ℚ) (inner : ℚ → ℚ → ℚ) (area dinv : List ℕ → ℤ) (paths : List ℕ → Finset (List ℕ)), CompOf a n → inner (nabC a) (e n) = ∑ D ∈ paths a, t ^ (area D) * q ^ (dinv D)
def claim_1 : Prop := ConjBelow ↔ ConjTouch

end Audit.A3257s13
