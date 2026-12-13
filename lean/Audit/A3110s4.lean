import Mathlib

set_option autoImplicit false

namespace Audit.A3110s4

abbrev RpCond {n : ℕ} (p : ℕ) (e : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, j ≤ i → ((p : ℤ) ^ (e i - e j)) ∣ A i j
abbrev Hp {n : ℕ} (p : ℕ) (e : Fin n → ℕ) : Type :=
  ∀ i, ZMod (p ^ e i)
def claim_1 : Prop :=
  ∀ {n : ℕ} {p : ℕ} (e : Fin n → ℕ),
    Nat.Prime p → (∀ i, 1 ≤ e i) → Monotone e →
    ∃ ψ : Matrix (Fin n) (Fin n) ℤ → Hp p e → Hp p e,
      (∀ (A : Matrix (Fin n) (Fin n) ℤ) (h : Fin n → ℤ),
        ψ A (fun i => ((h i : ℤ) : ZMod (p ^ e i))) =
          fun i => (((∑ j, A i j * h j) : ℤ) : ZMod (p ^ e i))) ∧
      (∀ A : Matrix (Fin n) (Fin n) ℤ, RpCond p e A →
        ψ A 0 = 0 ∧ ∀ x y, ψ A (x + y) = ψ A x + ψ A y) ∧
      (∀ A B : Matrix (Fin n) (Fin n) ℤ, RpCond p e A → RpCond p e B →
        ∀ x, ψ (A + B) x = ψ A x + ψ B x) ∧
      (∀ x, ψ (1 : Matrix (Fin n) (Fin n) ℤ) x = x) ∧
      (∀ A B : Matrix (Fin n) (Fin n) ℤ, RpCond p e A → RpCond p e B →
        ∀ x, ψ (A * B) x = ψ A (ψ B x)) ∧
      (∀ M : Hp p e →+ Hp p e, ∃ A : Matrix (Fin n) (Fin n) ℤ,
        RpCond p e A ∧ ∀ x, ψ A x = M x)

end Audit.A3110s4
