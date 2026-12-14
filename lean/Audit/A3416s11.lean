import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s11

def claim_1 : Prop :=
  ∀ {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]
    {q l n k r d : ℕ} {p0 e : ℕ},
    Nat.Prime p0 → 0 < e → q = p0 ^ e →
    Nat.card F = q → Nat.card E = q ^ l → Module.finrank F E = l →
    k + 1 ≤ d → d ≤ n - 1 → r = n - k → 2 ≤ r → 1 ≤ k →
    ∀ H : ℕ → ℕ → E,
      H 2 k ≠ 0 →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → H 1 j = 1) →
      (∀ u : ℕ, ∀ j : ℕ, 1 ≤ j → j ≤ k → H u j ≠ 0) →
      ∀ j : Fin (k - 1),
        (H 2 (j.val + 1) / H 2 k) ∉
          IntermediateField.adjoin F
            {x | ∃ i : Fin (k - 1), i ≠ j ∧ H 2 (i.val + 1) / H 2 k = x}

end Audit.A3416s11
