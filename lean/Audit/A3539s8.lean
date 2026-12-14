import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3539s8

noncomputable def mord (a b : ℕ) : ℕ := orderOf (a : ZMod b)

def claim_1 : Prop :=
  ∀ (q p k₀ k₁ k₂ : ℕ),
    (∃ (r e : ℕ), Nat.Prime r ∧ Odd r ∧ 0 < e ∧ q = r ^ e) →
    Nat.Prime p →
    Odd p →
    p ∣ q ^ 2 - 1 →
    k₀ = Nat.factorization (q - 1) 2 →
    k₁ = Nat.factorization (q - 1) p →
    k₂ = Nat.factorization (q + 1) p →
    ∀ k : ℕ, 0 < k →
      ((1 ≤ k ∧ k ≤ k₀ → mord q (2 ^ k) = 1) ∧
        (k₀ < k → mord q (2 ^ k) = 2 ^ (k - k₀)))

end Audit.A3539s8
