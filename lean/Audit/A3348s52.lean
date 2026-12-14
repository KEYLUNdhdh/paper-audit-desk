import Mathlib

set_option autoImplicit false

namespace Audit.A3348s52

def fallingFactorial (x : ℝ) (k : ℕ) : ℝ :=
  (Finset.range k).prod (fun i => x - (i : ℝ))

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (n k : ℕ) (D : Finset (ZMod p)),
    1 ≤ k → k ≤ n → D.card = n → n ≤ p - 2 →
    ∀ b : ZMod p,
      let Nk := (D.powerset.filter (fun s => s.card = k ∧ s.sum id = b)).card
      |(Nk : ℝ) - (1 : ℝ) / (p : ℝ) * (Nat.choose n k : ℝ)
        + ((-1 : ℝ) ^ k) / (p : ℝ) * (Nat.choose (k + p - n - 1) (p - n - 1) : ℝ)|
        ≤ (Nat.choose (k + p - n - 2) (p - n - 2) : ℝ)

end Audit.A3348s52
