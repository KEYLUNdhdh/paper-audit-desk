import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s10

def claim_1 : Prop :=
  ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (α : Type) (F : Type) [Field F] [Fintype F]
      (_pf : Nat.Prime (Fintype.card F))
      (_hF : (n : ℝ) ^ ((n : ℝ) / 2) < (Fintype.card F : ℝ))
      (D : Finset ℝ) (Gr : ℝ → Finset α) (p : α → ℝ),
      1 ≤ n → (∀ v, 0 ≤ p v) →
      (∑ d ∈ D.filter (fun d => 100 / Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ (d - (n : ℝ))),
        ∑ V ∈ Gr d, p V) ≤
        (1 + ε n) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ))

end Audit.A3562s10
