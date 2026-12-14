import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s2

def claim_1 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    ∀ (n : ℕ) (β : Type) (F : Type) [Field F] [Fintype F]
      (_pf : Nat.Prime (Fintype.card F))
      (_hF : (n : ℝ) ^ ((n : ℝ) / 2) < (Fintype.card F : ℝ))
      (D : Finset ℝ) (Gr : ℝ → Finset β) (p : β → ℝ),
      1 ≤ n → (∀ v, 0 ≤ p v) →
      (∑ d ∈ D.filter (fun d => (2 : ℝ) ^ (d - (n : ℝ)) ≤ α ^ n),
        ∑ V ∈ Gr d, p V) ≤ (n : ℝ) * α ^ n

end Audit.A3562s2
