import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s13

def claim_1 : Prop :=
  ∀ (p m k q : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Nat.Prime p → 0 < m → q = p ^ m → Fintype.card F = q →
    0 < k → k ∣ (q - 1) → k < q - 1 →
    ∃ C : Submodule F (Fin (2 * k + 2) → F),
      Module.finrank F C = k ∧
      (∀ c ∈ C, c ≠ 0 →
        k + 3 ≤ (Finset.univ.filter (fun i => c i ≠ 0)).card) ∧
      (∀ x ∈ C, (∀ c ∈ C, ∑ i, x i * c i = 0) → x = 0)

end Audit.A3454s13
