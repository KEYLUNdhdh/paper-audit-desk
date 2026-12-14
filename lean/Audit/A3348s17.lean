import Mathlib

set_option autoImplicit false

namespace Audit.A3348s17

def Nnum {F : Type} [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)).card
def claim_1 : Prop :=
  ∀ (F : Type) (p q : ℕ) [Field F] [Fintype F] [DecidableEq F] [CharP F p],
    Fintype.card F = q →
      ((Odd p ∧ Nat.Prime p → ∀ k : ℕ,
        ((∀ b : F, 0 < Nnum Finset.univ k b) ↔ 0 < k ∧ k < q)) ∧
       (p = 2 → ∀ (k : ℕ) (b : F), 2 < k → k < q - 2 → 0 < Nnum Finset.univ k b))

end Audit.A3348s17
