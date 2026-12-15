import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s19

def wt {n : ℕ} {F : Type} [Zero F] [DecidableEq F] (c : Fin n → F) : ℕ :=
  Finset.card (Finset.univ.filter fun i => c i ≠ 0)
def hermLCD {n : ℕ} {F : Type} [Field F] (tau : F ≃+* F) (C : Submodule F (Fin n → F)) : Prop :=
  ∀ x ∈ C, (∀ y ∈ C, ∑ i, x i * tau (y i) = 0) → x = 0
def codeParams {n k d : ℕ} {F : Type} [Field F] [DecidableEq F] (C : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F ↥C = k ∧ (∀ x ∈ C, x ≠ 0 → d ≤ wt x) ∧ (d = 0 ∨ ∃ x ∈ C, x ≠ 0 ∧ wt x = d)
def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m → ∀ n k : ℕ,
    k ≤ p ^ m - 2 → k ≤ n → n ≤ p ^ m + 1 →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = (p ^ m) ^ 2 →
    ∃ tau : F ≃+* F, (∀ x : F, tau (tau x) = x) ∧
    (∃ C : Submodule F (Fin n → F), codeParams (n := n) (k := k) (d := n - k + 1) C ∧ hermLCD tau C) ∧
    (∃ C : Submodule F (Fin n → F), codeParams (n := n) (k := n - k) (d := k + 1) C ∧ hermLCD tau C)

end Audit.A3454s19
