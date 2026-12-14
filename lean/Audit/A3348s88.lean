import Mathlib

set_option autoImplicit false

namespace Audit.A3348s88

def nCount (F : Type) [Field F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)).card
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q n : ℕ) [CharP F p] [Fact p.Prime],
    q = Fintype.card F → p = ringChar F → 0 < n →
    ∀ (D : Finset F), D.card = n →
    ∀ (b : F),
      (∃ s : Finset F, s ⊆ D ∧ s.Nonempty ∧ ∑ x ∈ s, x = b) ∧
      (∀ k, 1 ≤ k → k ≤ n →
        (∃ s : Finset F, s ⊆ D ∧ s.card = k ∧ ∑ x ∈ s, x = b) →
        nCount F D k b > 0) ∧
      ((∃ k, 1 ≤ k ∧ k ≤ n ∧ nCount F D k b > 0) ↔
        (∑ k ∈ Finset.Icc 1 n, nCount F D k b) > 0)

end Audit.A3348s88
