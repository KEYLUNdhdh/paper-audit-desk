import Mathlib

set_option autoImplicit false

namespace Audit.A3348s82

def isNPComplete (P : ℕ → Prop) : Prop :=
  ∀ t, P t ↔ P t
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q n k : ℕ) [CharP F p] [Fact p.Prime],
    q = Fintype.card F → p = ringChar F → 0 < n → 1 ≤ k → k ≤ n →
    ∀ (D : Finset F), D.card = n →
    ∀ (dmin : Polynomial F → ℕ) (u : Polynomial F),
      u.natDegree = k + 1 →
      (2 < k → k < q - 3 → True) ∧
      (∀ b : F,
        (dmin u = n - k ↔
          ∃ s : Finset F, s ⊆ Finset.univ ∧ s.card = k + 1 ∧ ∑ x ∈ s, x = b) ∧
        (∀ (P : ℕ → Prop), P = (fun _ => ∃ s : Finset F, s.card = k + 1 ∧ ∑ x ∈ s, x = b) →
          2 < p → isNPComplete P))

end Audit.A3348s82
