import Mathlib

set_option autoImplicit false

namespace Audit.A3348s37

open Finset
def R1 (p q k : ℕ) : ℤ := - (-1) ^ (k / p) * (Nat.choose (q / p - 1) (k / p) : ℤ)
def Rc (p q : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, k => R1 p q k
  | (c + 2), k => ∑ j ∈ Finset.range (k + 1), Rc p q (c + 1) j
def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p q c k : ℕ),
    CharP F p → p.Prime → Fintype.card F = q → (∃ n : ℕ, q = p ^ n) → 1 < c →
    Rc p q c k =
      - ∑ j ∈ Finset.range (k + 1),
        (-1) ^ (j / p) * (Nat.choose (k + c - 2 - j) (c - 2) : ℤ) *
          (Nat.choose (q / p - 1) (j / p) : ℤ)

end Audit.A3348s37
