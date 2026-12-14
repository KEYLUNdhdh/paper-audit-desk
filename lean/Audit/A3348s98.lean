import Mathlib

set_option autoImplicit false

namespace Audit.A3348s98

def UnimodalRange (f : Nat → Nat) (lo hi : Nat) : Prop :=
  ∃ m, lo ≤ m ∧ m ≤ hi ∧
    (∀ i, lo ≤ i → i < m → f i ≤ f (i + 1)) ∧
    (∀ i, m ≤ i → i < hi → f (i + 1) ≤ f i)

def claim_1 : Prop :=
  ∀ (q p r : Nat) (b : Fin q),
    p.Prime ∧ q = p ^ r →
    ∀ (N : Nat → Nat → Nat),
      UnimodalRange (fun k => N k b) 1 (q - 1) ∧
      ∀ k, 1 ≤ k → k ≤ q - 1 → N k b = N (q - k) b

end Audit.A3348s98
