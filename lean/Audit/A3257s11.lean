import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s11

def CompOf (a : List ℕ) (n : ℕ) : Prop := (∀ x ∈ a, 0 < x) ∧ a.sum = n
def DesMem (a : List ℕ) (k : ℕ) : Prop := ∃ pre suf : List ℕ, a = pre ++ suf ∧ pre ≠ [] ∧ suf ≠ [] ∧ pre.sum = k
def CompLe (a b : List ℕ) : Prop := ∀ k, DesMem b k → DesMem a k
def DPpath (b : List ℕ) : List ℕ := b
def claim_1 : Prop := ∀ (n : ℕ) (a : List ℕ) (q : ℚ) (Bfun Cfun : List ℕ → ℚ) (doff : List ℕ → List ℕ → ℤ) (S : Finset (List ℕ)), CompOf a n → (∀ b, b ∈ S ↔ (CompOf b n ∧ CompLe b a)) → Cfun a = ∑ b ∈ S, (-q) ^ ((a.length : ℤ) - (b.length : ℤ)) * q ^ (- doff a.reverse (DPpath b.reverse)) * Bfun b

end Audit.A3257s11
