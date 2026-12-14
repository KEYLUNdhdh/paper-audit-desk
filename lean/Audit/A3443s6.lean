import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s6

def inCyc {F : Type} [Field F] (α : F) (N i : ℕ) (x : F) : Prop :=
  x ≠ 0 ∧ ∃ k : ℕ, x = α ^ i * (α ^ N) ^ k

open scoped Classical in
noncomputable def claim_1 : Prop :=
  ∀ (p s m e₁ i q r : ℕ) (F : Type) [Field F] [Fintype F] (K : Subfield F) (α : F),
    p.Prime → 0 < s → 0 < m → q = p ^ s → r = q ^ m → Nat.card F = r →
    Nat.card K = q → IsPrimitiveRoot α (r - 1) → 0 < e₁ → e₁ ∣ r - 1 →
    0 ≤ i → i < e₁ →
    ((Finset.univ : Finset ({y : F // y ∈ K ∧ y ≠ 0} ×
        {x : F // inCyc α e₁ i x})).val.map (fun yx => yx.1.1 * yx.2.1)) =
      (((q - 1) * Nat.gcd ((r - 1) / (q - 1)) e₁) / e₁) •
        ((Finset.univ : Finset {x : F //
          inCyc α (Nat.gcd ((r - 1) / (q - 1)) e₁) i x}).val.map Subtype.val)

end Audit.A3443s6
