import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s3

def claim_1 : Prop :=
  ∀ (ε₀ ε₁ : ℝ), 0 < ε₀ → 0 < ε₁ →
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (α : Type) (F : Type) [Field F] [Fintype F]
        (_pf : Nat.Prime (Fintype.card F))
        (_hF : (n : ℝ) ^ ((n : ℝ) / 2) < (Fintype.card F : ℝ))
        (dpm : ℝ) (Gr : Finset α) (pX pY : α → ℝ),
        1 ≤ n → (∀ v, 0 ≤ pX v) → (∀ v, 0 ≤ pY v) →
        (∑ V ∈ Gr.filter (fun V => pX V < ε₁ * pY V), pX V) ≤
          (2 : ℝ) ^ (ε n * (n : ℝ)) * (2 : ℝ) ^ (n : ℝ) *
            ε₁ ^ (ε₀ * (n : ℝ) / 100)

end Audit.A3562s3
