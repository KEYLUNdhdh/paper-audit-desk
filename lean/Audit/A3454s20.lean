import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s20

def wt {n : ℕ} {F : Type} [Zero F] [DecidableEq F] (c : Fin n → F) : ℕ :=
  Finset.card (Finset.univ.filter fun i => c i ≠ 0)
def hermLCD {n : ℕ} {F : Type} [Field F] (tau : F ≃+* F) (C : Submodule F (Fin n → F)) : Prop :=
  ∀ x ∈ C, (∀ y ∈ C, ∑ i, x i * tau (y i) = 0) → x = 0
def isMDS {n k : ℕ} {F : Type} [Field F] [DecidableEq F] (C : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F ↥C = k ∧ ∀ x ∈ C, x ≠ 0 → n + 1 - k ≤ wt x
def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m → ∀ k n : ℕ, k ≤ n →
    (((n ≤ p ^ m + 1) ∧ (k ≤ p ^ m - 2 ∨ n - k ≤ p ^ m - 2)) ∨
    ((Odd (p ^ m)) ∧ (n = 2 * k ∨ n = 2 * k + 1 ∨ n = 2 * k + 2) ∧ 0 < k ∧ k ∣ (p ^ m) ^ 2 - 1 ∧ ¬ k ∣ p ^ m + 1 ∧ k < (p ^ m) ^ 2 - 1) ∨
    ((∃ t : ℕ, p ^ m = 2 ^ t) ∧ 8 ≤ p ^ m ∧ n = p ^ m + 2 ∧ (k = 3 ∨ k = p ^ m - 1))) →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = (p ^ m) ^ 2 →
    ∃ tau : F ≃+* F, (∀ x : F, tau (tau x) = x) ∧
    ∃ C : Submodule F (Fin n → F), isMDS (n := n) (k := k) C ∧ hermLCD tau C

end Audit.A3454s20
