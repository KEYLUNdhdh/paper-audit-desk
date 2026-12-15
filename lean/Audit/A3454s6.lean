import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s6

def wt {n : ℕ} {F : Type} [Zero F] [DecidableEq F] (c : Fin n → F) : ℕ :=
  Finset.card (Finset.univ.filter fun i => c i ≠ 0)
def euclLCD {n : ℕ} {F : Type} [Field F] (C : Submodule F (Fin n → F)) : Prop :=
  ∀ x ∈ C, (∀ y ∈ C, ∑ i, x i * y i = 0) → x = 0
def codeParams {n k d : ℕ} {F : Type} [Field F] [DecidableEq F] (C : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F ↥C = k ∧ (∀ x ∈ C, x ≠ 0 → d ≤ wt x) ∧ (d = 0 ∨ ∃ x ∈ C, x ≠ 0 ∧ wt x = d)
def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m → ∀ (n k d : ℕ),
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ m →
    (∃ C : Submodule F (Fin n → F), codeParams (n := n) (k := k) (d := d) C) → k ≤ n →
    (((p = 2) ∧ (k ≤ p ^ m - 2 ∨ n - k ≤ p ^ m - 2)) ∨
     ((Odd p) ∧ (2 * k + 3 ≤ p ^ m ∨ 2 * (n - k) + 3 ≤ p ^ m))) →
    ∃ C : Submodule F (Fin n → F), codeParams (n := n) (k := k) (d := d) C ∧ euclLCD C

end Audit.A3454s6
