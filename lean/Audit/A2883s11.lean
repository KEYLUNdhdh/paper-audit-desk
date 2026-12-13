import Mathlib

set_option autoImplicit false

namespace Audit.A2883s11

def hadamardZ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j : Fin n, A i j * A j i = if i = j then 1 else 0

def claim_1 : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ∃ A : Matrix (Fin (Nat.choose (r + 1) 2)) (Fin (Nat.choose (r + 1) 2)) ℤ,
      hadamardZ (Nat.choose (r + 1) 2) A ∧
      (A.map fun x : ℤ => (x : ℚ)).rank = r ∧
      ∀ i j : Fin (Nat.choose (r + 1) 2),
        ∃ a b : ℕ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          A i j = s * (Nat.choose a b : ℤ)

end Audit.A2883s11
