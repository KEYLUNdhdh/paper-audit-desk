import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s39

def claim_1 : Prop :=
  let EMC (n k s : ℕ) : Prop :=
    let m_val := Nat.choose n k - Nat.choose (n - s) k
    ∀ (F : Finset (Finset (Fin n))),
      (∀ A ∈ F, A.card = k) →
      (∀ M ⊆ F, (∀ X ∈ M, ∀ Y ∈ M, X ≠ Y → Disjoint X Y) → M.card ≤ s) →
      F.card ≤ m_val
  let Theorem_1 : Prop :=
    ∃ (s_0 : ℕ), ∀ (s : ℕ), s ≥ s_0 →
      ∀ (n k : ℕ), n * 3 ≥ 5 * s * k - 2 * s →
        EMC n k s
  let Theorem_14 : Prop :=
    ∀ (eps : ℝ), eps > 0 →
      ∃ (s_0 : ℕ), ∀ (s : ℕ), s ≥ s_0 →
        ∀ (n k : ℕ), (n : ℝ) ≥ (s : ℝ) + (1.666 + eps) * (s : ℝ) * (k - 1 : ℝ) →
          EMC n k s
  Theorem_14 → Theorem_1

end Audit.A3526s39
