import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3137s2

def claim_1 : Prop :=
  ∀ (n k r : ℕ) (E : Type) [Field E] [Fintype E],
    ∀ (Rminor : Finset ℕ → Finset ℕ → E) (c : Finset ℕ → E)
      (σ : Finset ℕ → Finset ℕ → ℤ),
      ∃ P : Finset ℕ → E,
        ((Finset.Icc 1 (n - k - 1)).powersetCard r).card =
          Nat.choose (n - k - 1) r ∧
        ∀ J : Finset ℕ, J ⊆ Finset.Icc 1 (n - k - 1) → J.card = r →
          P J =
            ∑ T1 ∈ (Finset.Icc 1 (k + 1)).powerset,
              ∑ T2 ∈ J.powerset,
                if T1.card + T2.card = r then
                  (-1 : E) ^ (σ J T2) * Rminor T1 (J \ T2) *
                    c (T1 ∪ T2.image (fun i => i + (k + 1)))
                else 0

end Audit.A3137s2
