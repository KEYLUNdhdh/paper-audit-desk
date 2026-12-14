import Mathlib

set_option autoImplicit false

namespace Audit.A3348s90

def claim_1 : Prop :=
  ∀ (p q k : ℕ) [NeZero k] (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (b : F) (y : Fin k → F),
    Nat.Prime p → CharP F p → Fintype.card F = q → 0 < k → p ∣ k →
    ((∃ x : Fin k → F, (∑ i, x i) = b ∧
      ∀ i, i ≠ 0 → x 0 - x i = y i) ↔
    ((∀ i, i ≠ 0 → y i ≠ 0) ∧
     (∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → y i ≠ y j) ∧
     (∑ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ 0), y i) = -b))

end Audit.A3348s90
