import Mathlib

set_option autoImplicit false

namespace Audit.A2540s3

def ContainsAP (k : ℕ) (N : ℕ) (A : Finset (ZMod N)) : Prop :=
  ∃ a r : ZMod N, r ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod N) * r ∈ A

def HoldsAt (δ : ℝ) (k N : ℕ) : Prop :=
  Nat.Prime N → ∀ A : Finset (ZMod N), δ * (N : ℝ) ≤ (A.card : ℝ) → ContainsAP k N A

def claim_1 : Prop :=
  ∀ δ : ℝ, ∀ k : ℕ, 0 < δ → 3 ≤ k →
    ∃ N0 : ℕ,
      (∀ N : ℕ, N0 ≤ N → HoldsAt δ k N) ∧
      (∀ m : ℕ, m < N0 → ¬ ∀ N : ℕ, m ≤ N → HoldsAt δ k N)

end Audit.A2540s3
